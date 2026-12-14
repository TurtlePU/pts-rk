(** Decode an actual bit witness, then identify the only possible exponent
    at a pure power by comparing the odd and even division blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require StandardCapacity.
From UniformTarget Require Cut.
From ClosedCut Require Stopped.
From HierarchyTest Require Graphs.
From RankCut Require Arithmetic.
From RankSep Require Import Logic Interval.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation use x y:=(implication_elim _ _ _ _ x y).
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition calc {n}(c:term n):=read Stopped.law(fun _=>c)laws.
Lemma calc_sub {n m}(f:Fin n->term m)c:fsubst f(calc c)=calc(tsubst f c).
Proof. apply natural;reflexivity. Qed.
Lemma current {n} G (e:nat->term n)(d:derives G(calc(e 32))):derives G(read Stopped.law e laws).
Proof. unfold calc in d;erewrite agree;[exact d|intros i hit;do 32(destruct i as[|i];[discriminate hit|]);destruct i;[reflexivity|discriminate hit]]. Qed.
Lemma call C {n} G (e:nat->term n) l p
 (d:derives G(read C e(bind l p)))(small:forall i,In i l->derives G(less_equal(e i)(e 32))):derives G(read C e p).
Proof. induction l as[|i l ih];[exact d|]. apply ih;[|intros;apply small;now right].
 pose proof(all_at C G e i _ (e i)d)as a;rewrite self in a.
 exact(use a(small i(or_introl eq_refl))). Qed.
Definition four {n}(c a b d f:term n)i:=match i with 0=>a|1=>b|2=>d|3=>f|_=>c end.
Ltac sizes:=intros slot inside;cbn in inside;repeat destruct inside as[<-|inside];try contradiction;assumption.
Lemma norm {n} G (c x:term n)(d:derives G(calc c))(fit:derives G(less_equal x c)):
 derives G(conjunction(less_equal zero x)(equal(addition(multiplication(successor(addition zero zero))x)zero)x)).
Proof. pose(e:=four c x x x x);apply(call Stopped.law G e [0] normal_row (lhs(current G e d)));sizes. Qed.
Definition even {n}(x y:term n):=multiplication(addition x x)y.
Definition odd {n}(q v t:term n):=addition(multiplication(successor(addition q q))v)t.
Lemma disjoint {n} G(c q v t d:term n)(bank:derives G(calc c))
 (qf:derives G(less_equal q c))(vf:derives G(less_equal v c))(tf:derives G(less_equal t c))(df:derives G(less_equal d c))
 (rem:derives G(less_equal(successor t)v)):
 derives G(conjunction(less_equal v(odd q v t))(neg(equal(odd q v t)(even d v)))).
Proof. pose(e:=four c q v t d);pose(s:=lhs(rhs(current G e bank))).
 refine(use (call Stopped.law G e [0;1;2;3] blocks_row s _) rem);sizes. Qed.
Definition multiple {n}(c p v:term n):=existential(conjunction(less_equal(variable fzero)(trename fsucc c))
 (equal(trename fsucc p)(even(variable fzero)(trename fsucc v)))).
Lemma compare {n} G(c b p i v:term n)(bank:derives G(calc c))
 (bf:derives G(less_equal b c))(pf:derives G(less_equal p c))(ifit:derives G(less_equal i c))(vf:derives G(less_equal v c))
 (P:derives G(Arithmetic.power b p))(Pv:derives G(Arithmetic.power i v)):
 derives G(disjunction(equal b i)(disjunction(neg(less_equal v p))(multiple c p v))).
Proof. pose(e:=four c b p i v);refine(use(use(call Stopped.law G e [0;1;2;3] spacing_row (lhs(rhs(rhs(current G e bank)))) _)P)Pv);sizes. Qed.
Lemma isolate {n} G(c b p i v q t:term n)(bank:derives G(calc c))
 (bf:derives G(less_equal b c))(pf:derives G(less_equal p c))(ifit:derives G(less_equal i c))(vf:derives G(less_equal v c))
 (qf:derives G(less_equal q c))(tf:derives G(less_equal t c))
 (P:derives G(Arithmetic.power b p))(Pv:derives G(Arithmetic.power i v))
 (rem:derives G(less_equal(successor t)v))(repr:derives G(equal p(odd q v t))):derives G(equal i b).
Proof.
 pose(comp:=compare _ c b p i v bank bf pf ifit vf P Pv).
 eapply disjunction_elim;[exact comp|apply eq_sym_rule,here_rule|].
 eapply disjunction_elim;[apply here_rule| |].
 - apply source_ex_falso;eapply implication_elim;[apply here_rule|].
   apply under,under.
   pose(inc:=lhs(disjoint _ c q v t p bank qf vf tf pf rem)).
   pose(e:=set empty 0 v);exact(Uniform.GroundLogic.replace_name G e 1
     (Uniform.Language.Le(V 0)(V 1)) (odd q v t)p (eq_sym_rule _ _ _ repr) inc).
 - eapply existential_elim;[apply here_rule|].
   pose(l:=@trename n (S n) fsucc).
   match goal with |-derives (?M::map _ (?B::?A::?J))_=>pose(D:=M::map(frename fsucc)(B::A::J));pose(w:=here_rule (map(frename fsucc)(B::A::J)) M)end.
   assert(keep:forall F,derives G F->derives D(frename fsucc F)).
   { intros F pr;apply under;eapply ModelChoice.Moves.proof;[exact pr|intros x hx;apply in_map;now right;right]. }
   pose proof(keep _ bank)as a;assert(ren:frename fsucc(calc c)=calc(l c))by(apply raised;reflexivity);rewrite ren in a.
   pose(bad:=rhs(disjoint D (l c)(l q)(l v)(l t)(variable fzero)a(keep _ qf)(keep _ vf)(keep _ tf)(lhs w)(keep _ rem))).
   apply source_ex_falso;exact(use bad(StandardCapacity.eq_chain _ _ _ _ (eq_sym_rule _ _ _ (keep _ repr))(rhs w))).
Qed.
Definition decode i a:=witness 20 a(meet(bin Power i(V 20))(witness 21 a(witness 22 a
 (meet(bin Le(Next(V 22))(V 20))(bin Id a(oddpart(V 21)(V 20)(V 22))))))).
Lemma raw {n} C (e:nat->term n):read C e(decode(V 6)(V 7))=Graphs.bit(e 6)(e 7).
Proof. reflexivity. Qed.
Lemma onset {n} G(c b p:term n)(bank:derives G(calc c))(pf:derives G(less_equal p c))
 (refl:derives G(less_equal p p))(P:derives G(Arithmetic.power b p)):derives G(Graphs.bit b p).
Proof. pose(e:=set(set(fun _=>c)6 b)7 p). change(derives G(Graphs.bit(e 6)(e 7)));rewrite <-(raw Stopped.law e).
 apply(ex_at _ _ _ 20 _ p),conjunction_intro;[exact refl|]. apply conjunction_intro;[exact P|].
 apply(ex_at _ _ _ 21 _ zero),conjunction_intro;[exact(lhs(norm _ c p bank pf))|].
 apply(ex_at _ _ _ 22 _ zero),conjunction_intro;[exact(lhs(norm _ c p bank pf))|].
 apply conjunction_intro;[exact(lhs P)|apply eq_sym_rule;exact(rhs(norm _ c p bank pf))].
Qed.
