import sys,time;import numpy as np;from scipy.optimize import minimize;import search as M
def fun(n,dl,kap,best):
    N=2*n*n
    def f(z):
        U=z[:-2].reshape(2,n,n);p,r=z[-2:]  # F0=diag(p+r,p-r)
        ip=im=0;gp=[];gm=[]
        for a,b,c,d in M.grad(U,n):
            S,g=M.val((a+p+r,b,c,d+p-r),dl,kap);pos=S>0
            ip+=S[pos].sum();im-=S[~pos].sum();gp.append([h*pos for h in g]);gm.append([-h*(~pos) for h in g])
        ip/=N;im/=N
        if im<1e-7*dl*dl:return 1e3,np.zeros_like(z)
        R=ip/im;G=[[(h-R*k)/im/N for h,k in zip(A,B)] for A,B in zip(gp,gm)]
        ga=sum(A[0].sum() for A in G);gd=sum(A[3].sum() for A in G)
        if R<best[0]:best[0]=R;best[1]=z.copy();best[2]=im
        return R,np.r_[M.adj(G,n).ravel(),ga+gd,ga-gd]
    return f
def opt(n,dl,kap,z,rounds,it):
    best=[9e9,z,0];f=fun(n,dl,kap,best);f(z)
    rm=dl/2
    for k in range(rounds):
        # |F0|<=1 and 0<=rho<=delta/2: bounds p<=1-rm*.., use r fixed then box
        r=best[1][-1];b=[(None,None)]*(2*n*n)+[(0,1-min(rm,.3 if k%2 else r) if k%2 else 1-r),(0,min(rm,.3)) if k%2 else (r,r)]
        z0=best[1].copy();z0[-2]=min(z0[-2],b[-2][1]);z0[-1]=np.clip(z0[-1],*b[-1])
        minimize(f,z0,jac=True,method='L-BFGS-B',bounds=b,options=dict(maxiter=it,maxfun=it+50,maxcor=30))
    return best
n,seed,T,kap=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]);t=time.time();r=np.random.default_rng(seed)
X,Y=np.meshgrid(np.arange(n)/n,np.arange(n)/n);res={}
def start(dl):
    U=np.zeros((2,n,n))
    for _ in range(r.integers(1,4)):
        c=r.uniform(0,1,2);ra=r.uniform(.15,.4);q=(1+dl)*r.uniform(.9,1.6)-1+.2*dl;DX=(X-c[0]+.5)%1-.5;DY=(Y-c[1]+.5)%1-.5
        D=np.hypot(DX,DY)+1e-9;U+=np.stack([DX,DY])/D*np.minimum(q*D,np.maximum(ra-D,0)*q*r.uniform(.3,1.5))
    return np.r_[U.ravel(),1-dl*r.uniform(.05,.4)*min(1,1/dl),dl*r.uniform(0,.2)*min(1,1/dl)]
j=0
while time.time()-t<T:
    dl=[1.,.5,2.,4.][j%4];j+=1
    b=opt(n,dl,kap,start(dl),4,150)
    res.setdefault(dl,[]).append((b[0],b[2]))
    if b[0]<1.3 and dl<=.5:
        z=b[1]
        for d2 in(.3,.15,.05,.01):
            c=d2/dl;z=z*c;z[-2]+=1-c;dl=d2;b=opt(n,dl,kap,z,2,150);z=b[1];res.setdefault(dl,[]).append((b[0],b[2]))
            if time.time()-t>T+8:break
print(f'n={n} k={kap}',' | '.join(f'd={d}: {min(v)[0]:.6f} (neg/d2 {min(v)[1]/d/d:.2g}, {len(v)} runs, {sum(q[0]<1 for q in v)} below 1)' for d,v in sorted(res.items())))
