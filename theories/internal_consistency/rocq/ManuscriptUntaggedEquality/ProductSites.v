(** The two rank fields of a zero-tagged product decode to the same fixed
    Church indices. Both recursive erasures and both real shifts survive
    inspection of the selected product. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptSourceCoherence Require Import UntaggedNodes UntaggedView.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticTyping Require ErasureFunctionCompare.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementProductView.
From ManuscriptErasureScope Require Scope.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Definition church x y:=pi_code(nc 3)(nc 3)x y.
Definition ready e:=And(tables e)(And(Le(Workspace.price(e 4))(e 2))
 (Le(AgreementScope.scope_width 5)(e 2))).
Lemma ready_ren e f:rename_formula f(ready e)=ready(act f e).
Proof. unfold ready;cbn[rename_formula];rewrite tables_ren;unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename.
 unfold AgreementScope.scope_width;rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Definition fields e n x y t l r a b u v:=
 And(site e n x l a)(And(site e(Succ n)y r b)
 (And(fact(e 3)(Succ(e 2))Shift[Zero;a;u])
 (And(fact(e 3)(Succ(e 2))Shift[Zero;lam dummy b;v])(And(fact(e 3)(Succ(e 2))Scope[n;church u v])(Eq(church u v)t))))).
Lemma fields_ren e n x y t l r a b u v f:
 rename_formula f(fields e n x y t l r a b u v)=fields(act f e)(rn f n)(rn f x)(rn f y)(rn f t)
 (rn f l)(rn f r)(rn f a)(rn f b)(rn f u)(rn f v).
Proof. unfold fields,church;cbn[rename_formula];rewrite !site_ren,!fact_rename,church_ren;cbn[map];
 unfold lam;rewrite ArithmeticBinaryConstructors.binary_rename,?church_ren;reflexivity. Qed.
Lemma read_view G e n x y t l r v
 (F:derives G(ready e))(L:derives G(Untagged.row(e 0)(e 1)x l))(R:derives G(Untagged.row(e 0)(e 1)y r))
 (sc:derives G(fact(e 3)(Succ(e 2))Scope[n;t]))(P:product_view G(e 4)(e 3)(Succ(e 2))(e 5)n(nc 0)(nc 0)l r t v):
 derives G(fields e n x y t l r(v 9)(v 10)(v 11)(v 12)).
Proof.
 destruct P as [A B ba bb i j ih jh sx sy shape].
 pose(T:=and_left _ _ _ F);pose(raw:=and_left _ _ _ (and_right _ _ _ T));pose(six:=and_right _ _ _ (and_right _ _ _ T)).
 pose(room:=and_left _ _ _ (and_right _ _ _ F));pose(digit:=and_right _ _ _ (and_right _ _ _ F)).
 pose(z:=AgreementScope.natural_row G 5 _ _ raw digit 0 ltac:(vm_compute;lia)).
 pose(three:=AgreementScope.natural_row G 5 _ _ raw digit 3 ltac:(vm_compute;lia)).
 pose(left:=ErasureFunctionCompare.high_equal G _ _ _ _ _ _ _ _ raw(eq_reflexivity _ _)z i three ih).
 pose(right:=ErasureFunctionCompare.high_equal G _ _ _ _ _ _ _ _ raw(eq_reflexivity _ _)z j three jh).
 pose(scope:=Scope.scope G _ _ _ _ _ _ six raw raw(reflexive _ _)room digit).
 apply and_intro;[apply and_intro;[exact L|apply and_intro;[exact A|exact(scope _ _ _ A)]]|].
 apply and_intro;[apply and_intro;[exact R|apply and_intro;[exact B|exact(scope _ _ _ B)]]|].
 apply and_intro;[exact sx|apply and_intro;[exact sy|]].
 assert(eq:derives G(Eq(church(v 11)(v 12))t)).
 { eapply transitivity;[|exact shape];apply ErasureFunctionCompare.tuple_equal;
   first[apply eq_reflexivity|apply ErasureFunctionCompare.sort_equal;assumption]. }
 apply and_intro;[eapply two_equal;[apply eq_reflexivity|apply symmetry;exact eq|exact sc]|exact eq].
Qed.
Theorem single G e n x y v t Z (F:derives G(ready e))(P:derives G(site e n(pi x y)v t))
 (use:forall J f l r a b u w,mv G J f->
 derives J(fields(act f e)(rn f n)(rn f x)(rn f y)(rn f t)l r a b u w)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(M:=and_left _ _ _ F).
 eapply(binary_node _ _ _ ArithmeticBinaryConstructors.PiNode x y _ _ (and_left _ _ _ M)(and_left _ _ _ P)).
 intros I f l r m L R E.
 pose proof(m _ F)as F';rewrite ready_ren in F'. pose proof(m _ P)as P';rewrite site_ren in P'.
 pose(code:=and_left _ _ _ (and_right _ _ _ P')).
 pose(row:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ E)code).
 pose(six:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ F'))).
 eapply(open_product _ _ _ _ _ _ (nc 0)(nc 0) l r _ _ six row);intros J g p u V.
 pose proof(u _ F')as F'';rewrite ready_ren in F''. pose proof(u _ L)as lrow;pose proof(u _ R)as rrow;rewrite row_ren in lrow,rrow.
 pose proof(u _ (and_right _ _ _ (and_right _ _ _ P')))as sc;rewrite fact_rename in sc.
 pose(D:=read_view J (act g(act f e)) _ _ _ _ _ _ p F'' lrow rrow sc V).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (rn g l)(rn g r)(p 9)(p 10)(p 11)(p 12)).
 - intros A h;pose proof(u _ (m _ h))as d;rewrite ArithmeticDomainSyntax.rename_formula_comp in d;exact d.
 - unfold fields,site,act in D|-*;rewrite !rename_term_comp in D;exact D.
Qed.
Print Assumptions single.
