(** Forward transport through a checked operation which preserves a
    variable head and extends an inert left child. The child callback
    admits different output terms and markings, and arbitrary arguments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction ArithmeticFusedOccurrenceCopyVariableSpine
 ArithmeticFusedOccurrenceCopySpineInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineFlow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model. Local Abbreviation rel:=ArithmeticFusedOccurrenceCopySpineInduction.rel. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopySpineInduction.rr.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation prior:=ArithmeticFusedOccurrenceCopySpineInduction.prior.
Definition smaller G A p f:=forall J g c l u a,ext G J g->rooms J(rn g(p 0))c l u a->derives J(rel A(ren g p)c(rn g f)l u a)->derives J(row(rn g(p 0))(rn g(p 1))u).
Record methods G A (e:fs):=Methods{
 leaf:forall J h p,ext G J h->(forall i,p i=rn h(e i))->forall c x l u a,rooms J(p 0)c l u a->derives J(rel A p c(var x)l u a)->derives J(row(p 0)(p 1)u);
 node:forall J h p,ext G J h->(forall i,p i=rn h(e i))->forall c f x l u a,rooms J(p 0)c l u a->smaller J A p f->derives J(rel A p c(app f x)l u a)->derives J(row(p 0)(p 1)u)
}.
Definition rooms_ren G D c l u a K f(mv:ext G K f)(B:rooms G D c l u a):rooms K(rn f D)(rn f c)(rn f l)(rn f u)(rn f a).
Proof. intros [|[|[|[|i]]]] b;[exact(mv _(B 0 b))|exact(mv _(B 1 b))|exact(mv _(B 2 b))|exact(mv _(B 3 b))|lia]. Defined.
Definition rel_change G A p c t l u a x (E:derives G(Eq t x))(H:derives G(rel A p c t l u a)):derives G(rel A p c x l u a).
Proof. eapply(ArithmeticUniformSweepInduction.move G A p c t l u a Zero c x l u a Zero);first[apply eq_reflexivity|exact E|exact H]. Defined.
Definition renamed G A p c t l u a K f(mv:ext G K f)(H:derives G(rel A p c t l u a)):derives K(rel A(ren f p)(rn f c)(rn f t)(rn f l)(rn f u)(rn f a)).
Proof. unfold rel in H|-*;pose proof(mv _ H)as e;rewrite ArithmeticRankedOccurrenceInduction.test_rename in e;exact e. Defined.
Theorem through G A e c t l u a(M:derives G(model(e 0)(e 1)))(ops:methods G A e)(B:rooms G(e 0)c l u a)
 (I:derives G(row(e 0)(e 1)t))(X:derives G(rel A e c t l u a)):derives G(row(e 0)(e 1)u).
Proof.
 eapply(ArithmeticFusedOccurrenceCopySpineInduction.run G A e c t l u a);[|exact B|exact I|exact X].
 intros K f mv p E c0 t0 l0 u0 a0 bounds ih inputs;pose proof(mv _ M)as m;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren,<-(E 0),<-(E 1)in m.
 pose(op0:=and_right _ _ _ inputs).
 eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row K(p 0)(p 1)t0 _ m(and_left _ _ _ inputs));[intros J g x mv2 eq|intros J g fn x mv2 eq old].
 all:rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;pose(pf:=ren g p);
 assert(params:forall i,pf i=rn(fun i=>g(f i))(e i))by(intro i;unfold pf,ren;rewrite E;apply rename_term_comp);
 pose(more:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv mv2);pose(newbounds:=rooms_ren _ _ _ _ _ _ _ _ mv2 bounds);
 pose(now:=renamed _ _ _ _ _ _ _ _ _ _ mv2 op0).
 - eapply(leaf G A e ops J(fun i=>g(f i))pf more params (rn g c0)x(rn g l0)(rn g u0)(rn g a0)newbounds);eapply rel_change;[apply symmetry;exact eq|exact now].
 - eapply(node G A e ops J(fun i=>g(f i))pf more params (rn g c0)fn x(rn g l0)(rn g u0)(rn g a0)newbounds);[|eapply rel_change;[apply symmetry;exact eq|exact now]].
   intros K1 h c1 l1 u1 a1 lift0 size0 record0;pose proof(mv2 _ ih)as aih;rewrite ArithmeticFusedOccurrenceCopySpineInduction.prior_ren in aih.
   pose proof(lift0 _ aih)as lifted;rewrite ArithmeticFusedOccurrenceCopySpineInduction.prior_ren in lifted;pose proof(lift0 _ old)as cell;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren in cell.
   pose proof(lift0 _ eq)as align;cbn [rename_formula]in align;rewrite ArithmeticBinaryConstructors.binary_rename in align.
   eapply(ArithmeticFusedOccurrenceCopySpineInduction.child K1 A(ren h pf)(rn h(rn g t0))c1(rn h fn)l1 u1 a1);[exact lifted|eapply right_equality;[exact align|apply ArithmeticBinaryConstructors.first_bound]|exact size0|exact cell|exact record0].
Qed.
End ArithmeticFusedOccurrenceCopySpineFlow.
Print Assumptions ArithmeticFusedOccurrenceCopySpineFlow.through.
