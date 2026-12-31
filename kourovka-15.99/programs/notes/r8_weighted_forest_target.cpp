// Weighted rooted-forest finite GNU certificate.  C++17.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
pair<U,U> T(pair<U,U> a,U w){return {(w-1)*a.first+a.second,(2*w-1)*a.first+a.second};}
pair<U,U> mult(pair<U,U> a,pair<U,U>b){return {a.first*b.first,a.second*b.second};}
int main(int argc,char**argv){
 const U N=argc>1?stoull(argv[1]):88013,K=12,cap=2*N;
 if(N>1621131||N<1)return 2;
 vector<uint32_t> fs((cap+1)*K);vector<uint8_t> used(cap+1),good(N+1);
 U assigned=0,skipped=0;
 auto add=[&](U a,U b){
  if(a<1||a>N||b>cap)return;
  good[a]=1; // every constructed pair is a witness, including discarded beam states.
  auto off=b*K;auto n=used[b];for(U i=0;i<n;i++)if(fs[off+i]==a)return;
  if(n>=K){++skipped;return;}fs[off+n]=a;++used[b];++assigned;
 };
 vector<pair<U,U>> side{{1,1}};set<pair<U,U>> S{{1,1}};
 for(size_t i=0;i<side.size();i++)for(U w:{1,2}){
  auto v=T(side[i],w);if(v.second<=24&&S.insert(v).second)side.push_back(v);
 }
 add(1,1);
 for(U b=1;b<=cap;b++)for(U i=0;i<used[b];i++){
  U a=fs[b*K+i];
  // Higher-rank roots are TERMINAL only. Never reuse their second coordinate.
  for(U w:{5,15}){U x=(w-1)*a+b;if(x<=N)good[x]=1;}
  for(U w:{1,2}){auto v=T({a,b},w);add(v.first,v.second);}
  for(size_t j=1;j<side.size();j++){
   auto [f,g]=side[j];add(a*f,b*g);
  }
 }
 // Exact particular positive witness for the remaining small value 25097.
 auto z=pair<U,U>(1,1);for(int op:{1,3,3,1,4,4,2,1,2,3,1}){
   if(op==3)z=mult(z,{1,2});else if(op==4)z=mult(z,{2,3});else z=T(z,op);
 }
 U special=14*z.first+z.second;
 if(z!=pair<U,U>(1642,2109)||special!=25097)return 3;
 if(N>=special)good[special]=1;
 // Products correspond to disjoint arithmetic-independent orders.
 for(U a=2;a<=N;a++)if(good[a])for(U b=2;b<=N/a;b++)if(good[b])good[a*b]=1;
 // Repair only the residual values, without enlarging the common beam.
 vector<pair<U,U>> tail_side{{1,1}};set<pair<U,U>> TS{{1,1}};
 for(size_t i=0;i<tail_side.size();i++)for(U w:{1,2}){
  auto v=T(tail_side[i],w);if(v.second<=256&&TS.insert(v).second)tail_side.push_back(v);
 }
 sort(tail_side.begin(),tail_side.end(),[](auto a,auto b){return a.second<b.second || (a.second==b.second&&a.first<b.first);});
 U repaired=0;
 for(U x=1;x<=N;x++)if(!good[x]){
  bool success=false;
  for(auto [f,g]:tail_side){if(success)break;
   for(U w:{2,5,15}){if(success)break;
    U den=(w-1)*f;
    for(U b=1;b<=min(cap,(x-1)/g);b++){
      U num=x-b*g;if(num%den)continue;
      U a=num/den;if(a<1||a>N)continue;
      for(U i=0;i<used[b];i++)if(fs[b*K+i]==a){
       // Candidate parent of multiplied forest. Valid as terminal for all w.
       good[x]=1;success=true;repaired++;
       cout<<"REPAIR "<<x<<" state "<<a<<" "<<b<<" side "<<f<<" "<<g<<" w "<<w<<"\n";
       break;
      }
      if(success)break;
    }
   }
  }
 }
 cout<<"repaired "<<repaired<<" tail_side "<<tail_side.size()<<"\n";
 U missing=0,last=0;
 cout<<"N "<<N<<" K "<<K<<" assigned "<<assigned<<" skipped "<<skipped<<" side "<<side.size()-1<<"\n";
 for(U a=1;a<=N;a++)if(!good[a]){if(missing<200)cout<<"MISSING "<<a<<"\n";missing++;last=a;}
 cout<<"special "<<special<<" missing_count "<<missing<<" largest_missing "<<last<<"\n";
 return missing?1:0;
}
