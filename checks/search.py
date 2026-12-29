# minimise R = int S+ / int S-  (S(F0)=0 when |F0|<=1, l<=0; theorem: R>=1). kappa<1 = control: S+ part l multiplied by kappa
import numpy as np,sys,time
from scipy.optimize import minimize
def val(F,dl,kap):
    a,b,c,d=F
    s1=a+d;s2=c-b;t1=a-d;t2=b+c
    A=np.sqrt(s1*s1+s2*s2)+1e-12;B=np.sqrt(t1*t1+t2*t2)+1e-12
    P=A/2;R=B/2;x=P+R;y=P-R;p=x-1;q=1-y;l=dl*(2*R-dl)
    S=np.where(p<=0,np.maximum(0,l),np.where((p<=dl)&(q<=dl),p*q,l))
    m1=(p<=0)&(l>0);m2=(p>0)&(p<=dl)&(q<=dl);m3=(p>0)&~m2
    SP=np.where(m2,q-p,0.);SR=np.where(m1|m3,2*dl,0.)+np.where(m2,q+p,0.)
    SD=np.where(m1|m3,2*(2*R-dl)-2*dl,0.)*0
    w=np.where(S>0,kap,1.)
    S=S*w;SP=SP*w;SR=SR*w
    gP=(s1/A/2,s2/A/2);gR=(t1/B/2,t2/B/2)
    return S,(SP*gP[0]+SR*gR[0],-SP*gP[1]+SR*gR[1],SP*gP[1]+SR*gR[1],SP*gP[0]-SR*gR[0])
def grad(U,n):
    # two triangles per cell
    dx=lambda V:(np.roll(V,-1,1)-V)*n
    dy=lambda V:(np.roll(V,-1,0)-V)*n
    u,v=U
    ux,uy,vx,vy=dx(u),dy(u),dx(v),dy(v)
    return [(ux,uy,vx,vy),(np.roll(ux,-1,0),np.roll(uy,-1,1),np.roll(vx,-1,0),np.roll(vy,-1,1))]
def adj(G,n):
    g=np.zeros((2,)+G[0][0].shape)
    ax=lambda W:(np.roll(W,1,1)-W)*n
    ay=lambda W:(np.roll(W,1,0)-W)*n
    for k,(a,b,c,d) in enumerate(G):
        if k==1:a,b,c,d=np.roll(a,1,0),np.roll(b,1,1),np.roll(c,1,0),np.roll(d,1,1)
        g[0]+=ax(a)+ay(b);g[1]+=ax(c)+ay(d)
    return g
def F0of(z):  # |F0|<=1, 2rho<=delta handled by map; F0=diag wlog (SO2xSO2)
    return z
def run(n,dl,kap,seed,it):
    r=np.random.default_rng(seed)
    # F0 = diag(P+rho,P-rho), rho in[0,dl/2], P+rho<=1
    def dec(a,b):
        rm=min(dl/2,1.);sb=1/(1+np.exp(-b));rho=rm*sb;sa=1/(1+np.exp(-a));P=(1-rho)*sa
        return P,rho,(1-rho)*sa*(1-sa),-sa*rm*sb*(1-sb),rm*sb*(1-sb)
    X,Y=np.meshgrid(np.arange(n)/n,np.arange(n)/n)
    U=np.zeros((2,n,n))
    kind=seed%4
    amp=(1+dl)*r.uniform(.3,1.5)
    if kind<2:
        for _ in range(8 if kind==0 else 25):
            k=r.integers(-3 if kind==0 else -6,4 if kind==0 else 7,2);ph=r.uniform(0,2*np.pi)
            U+=r.normal(size=(2,1,1))*np.sin(2*np.pi*(k[0]*X+k[1]*Y)+ph)/(2*np.pi*(1+np.hypot(*k)))
        U*=amp/np.sqrt((np.array(grad(U,n))**2).mean()*2+1e-9)
    elif kind==2: # conical bumps -> radial expansion cores
        for _ in range(r.integers(1,5)):
            c=r.uniform(0,1,2);ra=r.uniform(.12,.35);q=(1+dl)*r.uniform(.8,2.);DX=(X-c[0]+.5)%1-.5;DY=(Y-c[1]+.5)%1-.5
            D=np.hypot(DX,DY)+1e-9;f=np.minimum(q*D,np.maximum(ra-D,0)*r.uniform(.3,1.5)*q);U+=np.stack([DX,DY])/D*f
    else: U=amp*r.normal(size=(2,n,n))/n
    x0=np.r_[U.ravel(),r.normal(2,1),r.normal(-1,1.)]
    best=[9e9,None]
    def f(z):
        U=z[:-2].reshape(2,n,n);P,rho,Pa,Pb,rb=dec(z[-2],z[-1])
        Gs=grad(U,n);ip=im=0;gp=[];gm=[]
        for a,b,c,d in Gs:
            S,g=val((a+P+rho,b,c,d+P-rho),dl,kap)
            ip+=S[S>0].sum();im-=S[S<0].sum();pos=S>0
            gp.append([h*pos for h in g]);gm.append([-h*(~pos) for h in g])
        N=2*n*n;ip/=N;im/=N
        if im<1e-9:return 1e3,np.zeros_like(z)
        R=ip/im;G=[[ (h-R*k)/im/N for h,k in zip(A,B)] for A,B in zip(gp,gm)]
        gu=adj(G,n);ga=sum(A[0].sum() for A in G);gd=sum(A[3].sum() for A in G)
        dP=ga+gd;dr=ga-gd
        if R<best[0]:best[0]=R;best[1]=(z.copy(),im)
        return R,np.r_[gu.ravel(),dP*Pa,dP*Pb+dr*rb]
    if f(x0)[0]>=1e3:return None
    if seed==0 and it<5:
        g=f(x0)[1];v=r.normal(size=x0.size);e=1e-7;print('gradcheck',(f(x0+e*v)[0]-f(x0-e*v)[0])/2/e,g@v)
    z=x0;R0=f(x0)[0]
    for _ in range(4):
        z=minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it//4,maxcor=20,maxfun=it)).x
        z=best[1][0].copy()
    P,rho,*_=dec(z[-2],z[-1]);return R0,best[0],best[1][1],P,rho
if __name__=='__main__':
    n,it,T,off=map(int,sys.argv[1:5]);kap=float(sys.argv[5]);t=time.time();s=off
    if off==0:run(16,.5,1.,0,4)
    out=[]
    while time.time()-t<T:
        dl=[.1,.3,.5,1.,2.,4.][(s//4)%6];q=run(n,dl,kap,s,it)
        if q:out.append((dl,s%4)+q)
        s+=4*7+1 if 0 else 1 
    for d in(.1,.3,.5,1.,2.,4.):
        o=[q for q in out if q[0]==d]
        if o:
            m=min(o,key=lambda q:q[3]);print(f'n={n} k={kap} d={d} runs={len(o)} minR={m[3]:.5f} kind={m[1]} start={m[2]:.2f} neg={m[4]:.3g} P={m[5]:.3f} rho={m[6]:.3f} max={max(q[3] for q in o):.3f}')
