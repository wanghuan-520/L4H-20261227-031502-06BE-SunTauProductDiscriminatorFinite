#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Product = std::array<std::uint32_t,6>;

std::uint32_t reduce(const Product& digits, std::uint32_t modulus) {
    std::uint64_t r=0;
    for (auto part:digits) r=((r<<32) + part)%modulus;
    return static_cast<std::uint32_t>(r);
}

int main(int argc, char** argv) {
    if (argc!=5) throw std::runtime_error("need products, bounds, cap and witness paths");
    const auto cap=std::stoul(argv[3]);
    std::ifstream products(argv[1]), records(argv[2]), witness(argv[4],std::ios::binary);
    if (!products || !records || !witness || cap>30000000) throw std::runtime_error("input");
    std::vector<Product> values;
    for (Product x; products>>x[0]>>x[1]>>x[2]>>x[3]>>x[4]>>x[5];) values.push_back(x);
    std::vector<std::uint32_t> bounds;
    for (std::uint32_t i,m; records>>i>>m;) {
        if (i!=bounds.size()+1 || m==0 || (i>1 && m<bounds.back()))
            throw std::runtime_error("bad record");
        bounds.push_back(m);
    }
    if (values.size()!=bounds.size() || bounds.empty() || bounds.back()<cap)
        throw std::runtime_error("bad bounds");
    const auto started=std::chrono::steady_clock::now();
    // Mark composites from the evident factorization m = d*(m/d), no primality oracle.
    std::vector<bool> composite(cap+1);
    for (std::uint32_t d=2; d<=cap/d; ++d)
        for (auto m=d*d; m<=cap; m+=d) composite[m]=true;
    std::uint64_t checked=0, trivial=0;
    std::uint32_t previous=0;
    for (std::uint32_t m=2; m<cap; ++m) {
        while (bounds[previous]<=m) ++previous;
        if (!composite[m]) continue;
        const auto n=previous+1;
        if (n>m || (m%2==0 && n>m/2)) {
            ++trivial;
            continue;
        }
        unsigned char bytes[4]{};
        if (!witness.read(reinterpret_cast<char*>(bytes),4))
            throw std::runtime_error("truncated witness at "+std::to_string(m));
        const auto word=std::uint32_t(bytes[0])|(std::uint32_t(bytes[1])<<8)|
            (std::uint32_t(bytes[2])<<16)|(std::uint32_t(bytes[3])<<24);
        const auto i=word&((1u<<14)-1);
        const auto j=word>>14;
        if (!(i<j && j<n) || reduce(values[i],m)!=reduce(values[j],m))
            throw std::runtime_error("invalid collision at modulus "+std::to_string(m));
        ++checked;
    }
    if (witness.peek()!=std::ifstream::traits_type::eof()) throw std::runtime_error("extra witnesses");
    std::cout << "cap=" << cap << " verified=" << checked << " pigeonhole=" << trivial
              << " seconds=" << std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()
              << " stop=passed fixed range\n";
}
