#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

struct Tau {
    unsigned negative;
    std::uint64_t high, middle, low;

    std::uint64_t product_mod(std::uint64_t mod) const {
        const auto top = ((high << 32) | middle) % mod;
        auto magnitude = ((top << 32) | low) % mod;
        if (negative && magnitude != 0) magnitude = mod - magnitude;
        return magnitude == 0 ? 0 : magnitude * (magnitude - 1) % mod;
    }
};

bool prime(std::uint64_t modulus) {
    if (modulus < 2) return false;
    for (std::uint64_t divisor = 2; divisor <= modulus / divisor; ++divisor)
        if (modulus % divisor == 0) return false;
    return true;
}

int main(int argc, char **argv) {
    if (argc != 3) throw std::invalid_argument("expected coefficient file and modulus cap");
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("cannot open coefficients");
    const auto cap = std::stoull(argv[2]);
    if (cap == 0 || cap > std::numeric_limits<std::uint32_t>::max())
        throw std::invalid_argument("modulus cap must fit in uint32");
    std::vector<Tau> coefficients;
    Tau value{};
    while (input >> value.negative >> value.high >> value.middle >> value.low)
        coefficients.push_back(value);
    if (!input.eof() || coefficients.empty())
        throw std::runtime_error("invalid coefficient stream");

    // The timestamp m distinguishes residues for each modulus without clearing.
    std::vector<std::uint32_t> seen(cap);
    std::size_t covered = 0;
    for (std::uint64_t mod = 1; mod <= cap; ++mod) {
        std::size_t separated = 0;
        for (const auto& coefficient : coefficients) {
            const auto residue = coefficient.product_mod(mod);
            if (seen[residue] == mod) break;
            seen[residue] = static_cast<std::uint32_t>(mod);
            ++separated;
        }
        if (separated <= covered) continue;
        const bool is_prime = prime(mod);
        for (std::size_t n = covered + 1; n <= separated; ++n) {
            std::cout << n << ' ' << mod << '\n';
            if ((n == 1 && mod != 1) || (n == 37 && mod != 625) ||
                (n != 1 && n != 37 && !is_prime)) {
                std::cout.flush();
                std::cerr << "Unexpected modulus at index " << n << '\n';
                return 2;
            }
        }
        std::cout.flush();
        covered = separated;
        if (covered == coefficients.size()) {
            std::cerr << "Complete through n=" << covered << " at modulus " << mod << '\n';
            return 0;
        }
    }
    std::cerr << "Reached cap " << cap << " with verified coverage " << covered << '\n';
    return 1;
}
