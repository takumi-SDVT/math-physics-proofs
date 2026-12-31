// Independent positive-witness check for R8. Compile with g++ -std=c++17 -O2.
// Every stored pair represents a forest whose roots can all be made children.
// Truncation only discards witnesses. No completeness of the search is assumed.
#include <algorithm>
#include <cstdio>
#include <vector>
#include <utility>
using namespace std;
constexpr int N=1621131, K=16, D=256;
int a[N+1][K], cnt[N+1];
bool ok[N+1];
void add(int f,int g){
 if(g>N || cnt[g]==K) return;
 for(int j=0;j<cnt[g];++j) if(a[g][j]==f) return;
 a[g][cnt[g]++]=f;
}
int main(){
 vector<pair<int,int>> side;
 add(1,1); long long total=0;
 for(int g=1;g<=N;g++){
  total+=cnt[g];
  for(int j=0;j<cnt[g];j++){
   int f=a[g][j];
   // Terminal values. Only weights 1 and 2 may produce a new reusable pair.
   for(int b:{g,g+f,g+4*f,g+14*f}) if(b<=N) ok[b]=true;
   add(g,g+f); add(g+f,g+3*f);
   // All side factors have second coordinate at least 2. Copies get fresh primes.
   if(g>1 && g<=D) side.emplace_back(g,f);
   for(auto [s,t]:side){
    if(g*s>N) break;
    add(f*t,g*s);
   }
  }
 }
 // Ascending outer loop suffices: both proper factors precede their product.
 for(int i=2;i<=N;i++) if(ok[i]) for(int j=2;j<=N/i;j++) if(ok[j]) ok[i*j]=true;
 int missing=0;
 for(int i=1;i<=N;i++) if(!ok[i]) {if(missing<30) printf("%d ",i);missing++;}
 printf("\nstates=%lld side=%zu missing=%d\n",total,side.size(),missing);
 return missing!=0;
}
