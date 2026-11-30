"""Allow the admissible Greaves endpoint to be chosen independently of the switching level."""
from contextlib import contextmanager
from fractions import Fraction as Q
import sys
@contextmanager
def vary(tau,a,b,u):
    # u is the physical x-exponent of the upper marked prime.
    if u is None:
        yield
        return
    import smooth_general
    import cert_build_window as upper
    from main_s5 import DEGREE_SLACK
    U=u/tau;V=(1+DEGREE_SLACK-2*u)/tau;W=U-V
    assert 0<V<a<b<Q(1,3)<U<1 and u<Q(1,2)
    assert 2*b<U+V and 1<=U+V+a
    oldmap=[]
    def params(t):
        assert t==tau
        return U,V,W
    for mod in list(sys.modules.values())+[upper.s]:
        if mod is None or not hasattr(mod,'__dict__'):continue
        old=mod.__dict__.get('weight_params')
        if old and old is not params and getattr(old,'__name__','')=='weight_params':
            oldmap.append((mod,old));mod.weight_params=params
    try:yield
    finally:
        for mod,old in oldmap:mod.weight_params=old
