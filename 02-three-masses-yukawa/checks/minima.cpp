// Search for three positive masses with >=2 points of local minimum of U=sum m_i(1+al e^{-mu r})/r (=> >=6 zeros).
// For random triangles (longest side 1) and mu: pick a random point with positive definite Hessian for the masses that make it a
// zero, then count local minima of U on a grid and confirm each by Newton (gradient ~0, Hessian >0, distinct).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <ctime>
#include <string>
using namespace std; typedef double D;
D ax[3],ay[3],al,mu;
void ev(const D*m,D x,D y,D&gx,D&gy,D&a,D&b,D&c){gx=gy=a=b=c=0;for(int i=0;i<3;i++){D X=x-ax[i],Y=y-ay[i],r2=X*X+Y*Y,r=sqrt(r2),e=al*exp(-mu*r),g=(1+e*(1+mu*r))/(r2*r),k=3*g/r2+e*mu*mu/(r2*r);
  gx-=m[i]*g*X;gy-=m[i]*g*Y;a+=m[i]*(k*X*X-g);b+=m[i]*k*X*Y;c+=m[i]*(k*Y*Y-g);}}
bool masses(D l1,D l2,D*m){D l[3]={l1,l2,1-l1-l2},x=0,y=0;for(int i=0;i<3;i++){x+=l[i]*ax[i];y+=l[i]*ay[i];}
  for(int i=0;i<3;i++){D r=hypot(x-ax[i],y-ay[i]),e=al*exp(-mu*r);m[i]=l[i]*r*r*r/(1+e*(1+mu*r));}D s=m[0]+m[1]+m[2];for(int i=0;i<3;i++)m[i]/=s;
  D g,h,a,b,c;ev(m,x,y,g,h,a,b,c);return a>0&&a*c-b*b>0;}
int main(int c,char**v){D l0=atof(v[1]),l1=atof(v[2]);int seed=atoi(v[3]);D tl=atof(v[4]);int iso=c>5?atoi(v[5]):0;mt19937 G(seed);uniform_real_distribution<D> U(0,1);const int N=70;long tot=0;int hits=0;clock_t t0=clock();
  vector<D> px,py;vector<vector<D>> f(3);vector<int> id((N+1)*(N+1));D best=1e9;
  while(D(clock()-t0)/CLOCKS_PER_SEC<tl){D la=l0+(l1-l0)*U(G);al=pow(10,la);mu=pow(10,.7+1.5*U(G));
    D x,y;do{x=iso?.5:.5*U(G);y=.03+1.0*U(G);}while(hypot(1-x,y)>1.0001);if(iso&&U(G)<.3)y=.866+.8*U(G);
    ax[0]=0;ay[0]=0;ax[1]=1;ay[1]=0;ax[2]=x;ay[2]=y;px.clear();py.clear();for(int k=0;k<3;k++)f[k].clear();int n=0;
    for(int i=0;i<=N;i++)for(int j=0;i+j<=N;j++){D a=(D)i/N,b=(D)j/N,cc=1-a-b,X=b+cc*x,Y=cc*y;px.push_back(X);py.push_back(Y);id[i*(N+1)+j]=n++;for(int k=0;k<3;k++){D r=hypot(X-ax[k],Y-ay[k])+1e-9;f[k].push_back((1+al*exp(-mu*r))/r);}}
    vector<D> u(n);
    for(int s=0;s<25;s++){D a=U(G),b=U(G);if(a+b>1){a=1-a;b=1-b;}D m[3];if(!masses(a,b,m))continue;if(iso){D q=sqrt(m[0]*m[1]);m[0]=m[1]=q;}
      tot++;for(int i=0;i<n;i++)u[i]=m[0]*f[0][i]+m[1]*f[1][i]+m[2]*f[2][i];vector<pair<D,D>> S;
      for(int i=1;i<N;i++)for(int j=1;i+j<N;j++){int q=id[i*(N+1)+j];D z=u[q];if(z<=u[id[(i+1)*(N+1)+j]]&&z<=u[id[(i-1)*(N+1)+j]]&&z<=u[id[i*(N+1)+j+1]]&&z<=u[id[i*(N+1)+j-1]]&&z<=u[id[(i+1)*(N+1)+j-1]]&&z<=u[id[(i-1)*(N+1)+j+1]]){
        D X=px[q],Y=py[q],gx,gy,A,B,C;bool ok=true;D R=0;for(int k=0;k<40;k++){ev(m,X,Y,gx,gy,A,B,C);D d=A*C-B*B;if(A<=0||d<=0){ok=false;break;}D dx=-(C*gx-B*gy)/d,dy=-(A*gy-B*gx)/d;R=hypot(dx,dy);if(R>.03){dx*=.03/R;dy*=.03/R;}X+=dx;Y+=dy;if(R<1e-12)break;}
        if(!ok||R>1e-9)continue;bool nw=true;for(auto&t:S)if(hypot(t.first-X,t.second-Y)<1e-5)nw=false;if(nw)S.push_back({X,Y});}}
      if(S.size()>1){hits++;if(la<best){best=la;printf("la=%.4f mu=%.4f C=(%.4f,%.4f) m=(%.6g,%.6g,%.6g) n=%d (%.4f,%.4f) (%.4f,%.4f)\n",la,mu,x,y,m[0],m[1],m[2],(int)S.size(),S[0].first,S[0].second,S[1].first,S[1].second);}}}}
  printf("tested %ld mass sets, hits %d, lowest log10 alpha %.4f\n",tot,hits,best);}
