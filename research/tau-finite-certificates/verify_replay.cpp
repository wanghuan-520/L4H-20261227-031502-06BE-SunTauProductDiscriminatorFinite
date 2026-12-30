#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using LimbRow = std::array<std::uint32_t, 6>;

std::uint32_t reduce(const LimbRow& row, std::uint32_t modulus) {
    std::uint64_t residue = row.front();
    for (std::size_t i = 1; i < row.size(); ++i)
        residue = ((residue << 32) + row[i]) % modulus;
    return static_cast<std::uint32_t>(residue);
}

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("expected exact product and modulus table");
    std::ifstream products(argv[1]);
    std::ifstream replay(argv[2]);
    if (!products || !replay) throw std::runtime_error("missing input file");
    constexpr std::uint32_t length = 13585;
    std::vector<LimbRow> values(length);
    for (auto& row : values)
        for (auto& part : row)
            if (!(products >> part)) throw std::runtime_error("short product input");
    std::uint32_t extra{};
    if (products >> extra || !products.eof())
        throw std::runtime_error("extra product input");

    std::vector<std::uint32_t> bounds;
    for (std::uint32_t i = 1; i <= length; ++i) {
        std::uint32_t index{}, modulus{};
        if (!(replay >> index >> modulus) || index != i || modulus == 0 ||
            (!bounds.empty() && modulus < bounds.back()))
            throw std::runtime_error("invalid replay table");
        bounds.push_back(modulus);
    }
    if (replay >> extra || !replay.eof())
        throw std::runtime_error("extra replay input");

    const std::uint32_t cap = bounds.back();
    if (cap > 30000000) throw std::runtime_error("replay exceeds verifier capacity");
    std::vector<bool> composite(cap + 1, false);
    composite[1] = true;
    for (std::uint32_t p = 2; p <= cap / p; ++p)
        if (!composite[p])
            for (std::uint32_t multiple = p * p; multiple <= cap; multiple += p)
                composite[multiple] = true;

    std::vector<std::uint32_t> residues;
    std::vector<std::uint32_t> visited(cap);
    std::uint32_t first = 0, rejected = 0, records = 0;
    while (first < length) {
        const std::uint32_t bound = bounds[first];
        const auto end = std::upper_bound(bounds.begin() + first, bounds.end(), bound);
        const std::uint32_t last = static_cast<std::uint32_t>(end - bounds.begin());
        for (std::uint32_t k = first; k < last; ++k) {
            const auto n = k + 1;
            const bool valid = n == 1 ? bound == 1 : n == 37 ? bound == 625 : !composite[bound];
            if (!valid) throw std::runtime_error("incorrect modulus classification");
        }

        // For each smaller modulus, use its first prefix requiring a new record.
        const std::uint32_t start = first == 0 ? 1 : bounds[first - 1];
        for (std::uint32_t m = start; m < bound; ++m) {
            bool collision = false;
            for (std::uint32_t k = 0; k <= first; ++k) {
                const auto r = reduce(values[k], m);
                if (visited[r] == m) {
                    collision = true;
                    break;
                }
                visited[r] = m;
            }
            if (!collision) {
                std::cerr << "Missing collision at modulus " << m << " and index " << first + 1 << '\n';
                return 1;
            }
            ++rejected;
        }

        residues.clear();
        for (std::uint32_t k = 0; k < last; ++k)
            residues.push_back(reduce(values[k], bound));
        std::sort(residues.begin(), residues.end());
        if (std::adjacent_find(residues.begin(), residues.end()) != residues.end()) {
            std::cerr << "Claimed separator " << bound << " fails at index " << last << '\n';
            return 1;
        }
        first = last;
        ++records;
    }
    std::cout << "Certified " << length << " exact minima with " << records
              << " record separators and " << rejected << " collision checks\n";
}
