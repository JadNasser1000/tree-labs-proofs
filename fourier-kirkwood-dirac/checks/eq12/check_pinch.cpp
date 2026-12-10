// Exhaustive operator-basis verification on Z/4 x Z/4, with Gaussian integers.
// Builds spatial/Fourier block projections, then applies characteristic transforms.
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Gaussian {
    int re = 0;
    int im = 0;
    friend bool operator==(Gaussian a, Gaussian b) { return a.re == b.re && a.im == b.im; }
    friend Gaussian operator+(Gaussian a, Gaussian b) { return {a.re+b.re, a.im+b.im}; }
    friend Gaussian operator*(Gaussian a, Gaussian b) {
        return {a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re};
    }
};
Gaussian conj(Gaussian a) { return {a.re, -a.im}; }
constexpr int n = 16;
using Matrix = std::array<std::array<Gaussian,n>,n>;

int add(int a, int b) { return ((a%4+b%4)%4) + 4*((a/4+b/4)%4); }
int neg(int a) { return (4-a%4)%4 + 4*((4-a/4)%4); }
int sub(int a, int b) { return add(a, neg(b)); }
Gaussian character(int k, int x) {
    constexpr std::array<Gaussian,4> i_powers = {{{1,0},{0,1},{-1,0},{0,-1}}};
    return i_powers[(k%4*(x%4) + k/4*(x/4))%4];
}
using Subgroup = std::array<bool,n>;
std::vector<int> reps(const Subgroup& group) {
    std::vector<int> result;
    std::array<bool,n> seen{};
    for (int x=0; x<n; ++x) if (!seen[x]) {
        result.push_back(x);
        for (int h=0; h<n; ++h) if (group[h]) seen[add(x,h)] = true;
    }
    return result;
}
Gaussian characteristic(const Matrix& matrix, int t, int eta) {
    Gaussian sum;
    for (int x=0; x<n; ++x) {
        int y=add(x,t);
        sum = sum + matrix[x][y]*character(eta,y);
    }
    return sum;
}
void require(bool condition) {
    if (!condition) throw std::runtime_error("pinching identity failed");
}

void check(const Subgroup& u, const Subgroup& v) {
    int nu=0, nv=0;
    Subgroup u_ann{};
    for (int j=0; j<n; ++j) {
        nu+=u[j]; nv+=v[j];
        u_ann[j] = true;
        for (int x=0; x<n; ++x)
            if (u[x] && !(character(j,x)==Gaussian{1,0})) u_ann[j]=false;
    }
    std::vector<Matrix> projectors;
    for (int a : reps(v)) for (int b : reps(u_ann)) {
        Matrix scaled{}; // |U|P_ab, formed in the original position basis
        for (int x=0; x<n; ++x) for (int y=0; y<n; ++y)
            if (v[sub(x,a)] && u[sub(x,y)]) scaled[x][y]=character(b,sub(x,y));
        projectors.push_back(scaled);
    }
    for (int r=0; r<n; ++r) for (int s=0; s<n; ++s) {
        Matrix pinched{};
        for (const auto& proj : projectors)
            for (int x=0; x<n; ++x) for (int y=0; y<n; ++y)
                pinched[x][y] = pinched[x][y] + proj[x][r]*conj(proj[y][s]);
        for (int t=0; t<n; ++t) for (int eta=0; eta<n; ++eta) {
            Gaussian expected;
            if (v[t] && u_ann[eta] && add(r,t)==s)
                expected = Gaussian{nu*nu,0}*character(eta,s);
            require(characteristic(pinched,t,eta) == expected);
        }
    }
    std::cout << "|U|=" << nu << " |V|=" << nv << " blocks=" << projectors.size()
              << " rank=" << nv/nu << " checked=" << n*n*n*n << "\n";
}
int main() {
    Subgroup zero{}, diagonal2{}, diagonal4{}, parity{}, whole{};
    zero[0]=true; diagonal2[0]=diagonal2[10]=true;
    for (int x=0; x<n; ++x) {
        diagonal4[x]=x%4==x/4;
        parity[x]=(x%4)%2==(x/4)%2;
        whole[x]=true;
    }
    check(zero,zero); check(zero,whole); check(diagonal2,parity);
    check(diagonal4,parity); check(diagonal4,diagonal4);
    std::cout << "PASS exact Gaussian-integer pinching on every matrix unit\n";
}

