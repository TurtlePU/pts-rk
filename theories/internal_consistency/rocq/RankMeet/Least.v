(** A least numerical cover selects the intersection. A single descent
    can discard any unwanted bit while retaining the other positive bits. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Mask Edges Domain Singleton.
From RankMeet Require Import Rows.
Import FirstOrder FunctionalSyntax ListNotations.
Definition need i:=meet(digit i 2)(digit i 0).
Definition cover x:=all 9(imp(need 9)(digit 9 x)).
Definition leq x y:=bin Le(V x)(V y).
Definition minimum:=bounded 10(V 2)(imp(cover 10)(leq 4 10)).
Definition winner:=witness 4(V 2)(meet(cover 4)minimum).
Definition retention:=all 9(imp(no(bin Id(V 9)(V 6)))(imp(digit 9 4)(digit 9 10))).
Definition smaller:=meet(leq 10 4)(meet(no(leq 4 10))retention).
Definition deletion:=bounded 4(V 2)(all 6(imp(digit 6 4)(ex 10 smaller))).
Definition exact_bits:=all 6(meet(imp(digit 6 4)(need 6))(imp(need 6)(digit 6 4))).
Definition collected:=witness 4(V 2)exact_bits.
Lemma move_bit {n} G (i j a:term n)(eq:derives G(equal i j))(hit:derives G(HierarchyTest.Graphs.bit i a)):
 derives G(HierarchyTest.Graphs.bit j a).
Proof. pose(F:=HierarchyTest.Graphs.bit (@variable(S n) fzero)(trename fsucc a)).
 assert(inst:forall t,instantiate F t=HierarchyTest.Graphs.bit t a)by
 (intro;unfold instantiate,F;rewrite HierarchyTest.Language.bit_sub,instance_shift_term;reflexivity).
 rewrite <-(inst j);eapply equality_replace;[exact eq|rewrite inst;exact hit]. Qed.
Local Ltac fetch e H P:=constr:(mem window H P ltac:(cbn;tauto) _ e).
Lemma repaired:seq window[smaller;cover 4;no(need 6)](cover 10).
Proof. intro_all;assume.
 apply(have window _ (no(bin Id(V 9)(V 6)))).
 { assume;apply(useA _ _(need 6));[hyp|].
   match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H (need 9) in pose(x:=p);
    let p:=fetch e H (bin Id(V 9)(V 6)) in pose(E:=p)end.
   apply conjunction_intro;apply(move_bit _ (e 9)(e 6) _ E);[exact(conjunction_left _ _ _ _ x)|exact(conjunction_right _ _ _ _ x)]. }
 apply(useA _ _(digit 9 4)).
 - apply(useA _ _ (no(bin Id(V 9)(V 6))));[apply(take _ _ 9);apply(right _ _ (no(leq 4 10))),(right _ _ (leq 10 4));hyp|hyp].
 - apply(useA _ _(need 9));[apply(take _ _ 9);hyp|hyp].
Qed.
Definition guard:=meet(leq 4 2)(meet(cover 4)minimum).
Lemma admitted_good {n} G (a h:term n)(nm:derives G(name true a h)):derives G(Uniform.Selector.good a).
Proof. pose(old:=original _ _ _ _ nm).
 exact(Cut.down _ _ _ (RankCut.Geometry.order_rank _ _ _ old)(RankExt.Endpoint.band_bound _ _ _ old)). Qed.
Lemma least_exact:seq window[guard;deletion;named true 2 3]exact_bits.
Proof.
 intro_all;apply pair;assume.
 - apply(cases _ _ (need 6));[hyp|apply falseE].
   openw 10 smaller.
   { apply(useA _ _ (digit 6 4));[apply(take _ _ 6);
     apply(useA _ _ (leq 4 2));[apply(take _ _ 4);hyp|apply(left _ _ _ (meet(cover 4)minimum));hyp]|hyp]. }
   apply(useA _ _(leq 4 10));[apply(left _ _ _ retention),(right _ _(leq 10 4));hyp|].
   apply(useA _ _ (cover 10));[apply(useA _ _(leq 10 2));[apply(take _ _ 10);
     apply(right _ _(cover 4)),(right _ _(leq 4 2));hyp|]|].
   + match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H (named true 2 3) in pose(nm:=p);
     let p:=fetch e H guard in pose(g:=p);let p:=fetch e H smaller in pose(sm:=p)end.
     rewrite read_name in nm by discriminate.
     exact(Cut.below_twice _ (e 2)(e 4)(e 10)(admitted_good _ _ _ nm)(conjunction_left _ _ _ _ g)(conjunction_left _ _ _ _ sm)).
   + apply(have window _ (cover 4));[apply(left _ _ _ minimum),(right _ _(leq 4 2));hyp|inherited repaired].
 - match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H guard in pose(g:=p);let p:=fetch e H (need 6) in pose(b:=p)end.
   exact(implication_elim _ _ _ _ (all_at window _ e 9 (imp(need 9)(digit 9 4)) (e 6)(conjunction_left _ _ _ _(conjunction_right _ _ _ _ g))) b).
Qed.
Theorem collect:seq window[winner;deletion;named true 2 3]collected.
Proof. openw 4 guard;[hyp|apply give,pair;[apply(left _ _ _ (meet(cover 4)minimum));hyp|inherited least_exact]]. Qed.
Print Assumptions collect.
