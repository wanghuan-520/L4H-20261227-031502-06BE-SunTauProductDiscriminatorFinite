#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Tau = std::array<std::uint64_t, 4>;

std::uint32_t residue(const Tau& x, std::uint32_t m) {
    auto a = ((x[1] << 32) | x[2]) % m;
    a = ((a << 32) | x[3]) % m;
    if (x[0] && a) a = m-a;
    return a ? a*(a-1)%m : 0;
}

int main(int argc, char** argv) {
    if (argc != 5) throw std::runtime_error("need tau, bounds, cap, and witness paths");
    std::ifstream coeffs(argv[1]), table(argv[2]);
    std::ofstream witness(argv[4], std::ios::binary);
    if (!coeffs || !table || !witness) throw std::runtime_error("open");
    const auto cap = std::stoul(argv[3]);
    std::vector<Tau> tau;
    for (Tau x; coeffs >> x[0] >> x[1] >> x[2] >> x[3];) tau.push_back(x);
    std::vector<std::uint32_t> bounds;
    for (std::uint32_t n,m; table >> n >> m;) {
        if (n != bounds.size()+1 || (n>1 && m<bounds.back())) throw std::runtime_error("table");
        bounds.push_back(m);
    }
    if (tau.size()!=bounds.size() || bounds.back() < cap || tau.size() >= (1u<<14))
        throw std::runtime_error("invalid dimensions");
    std::vector<bool> composite(cap+1);
    for (std::uint32_t p=2; p<=cap/p; ++p)
        if (!composite[p])
            for (auto m=p*p; m<=cap; m+=p) composite[m]=true;
    std::vector<std::uint32_t> stamp(cap), pos(cap);
    std::unordered_map<std::uint32_t, unsigned> pair_count;
    std::uint64_t checks=0, covered=0, skipped=0, needs=0;
    const auto started=std::chrono::steady_clock::now();
    std::uint32_t h=0;
    for (std::uint32_t m=2; m<cap; ++m) {
        while (bounds[h]<=m) ++h;
        if (!composite[m]) continue;
        const auto n=h+1;
        ++needs;
        if (n>m || (m%2==0 && n>m/2)) {
            ++skipped;
            continue;
        }
        std::uint32_t pair=0;
        for (std::uint32_t j=0; j<n; ++j) {
            ++checks;
            const auto r=residue(tau[j],m);
            if (stamp[r]==m) {
                pair=(j<<14)|pos[r];
                break;
            }
            stamp[r]=m;
            pos[r]=j;
        }
        if (pair==0) throw std::runtime_error("collision absent for modulus "+std::to_string(m));
        ++pair_count[pair];
        ++covered;
        // Payload is four little-endian bytes, in increasing order of moduli.
        const char bytes[4] = {char(pair),char(pair>>8),char(pair>>16),char(pair>>24)};
        witness.write(bytes,4);
    }
    if (!witness) throw std::runtime_error("write");
    std::uint64_t singleton=0, top=0;
    for (const auto& e: pair_count) {
        singleton += e.second==1;
        top=std::max(top,std::uint64_t(e.second));
    }
    std::cout << "cap=" << cap << " composites=" << needs << " pigeonhole=" << skipped
              << " explicit=" << covered << " distinct_pairs=" << pair_count.size()
              << " singletons=" << singleton << " biggest_pair=" << top
              << " residue_evaluations=" << checks << " seconds="
              << std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()
              << " stop=passed fixed range\n";
}
