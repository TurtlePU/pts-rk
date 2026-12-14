(** Regularity carried by the equality child at its original proof key.
    The grade and both tables belong to the same measured formation. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRules Require Physical Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Packet Reserve Side.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptTraceRegularity Require Trace.
From SourceInduction Require Import PacketRows.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticUniversalBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation st:=subst_term.

Definition branch z c j (a:nat->term):=
 Imp(Eq j(ej(a 0)(a 1)(a 2)(a 3)(a 4)))(Reserve.typed z(a 0)(a 1)(a 4)c).
Definition property z c j:=ArithmeticBoundedQuantifierBlocks.alls 5 z(branch(up 5 z)(up 5 c)(up 5 j)Var).
Definition extra:=property(Var 2)(Var 1)(Var 0).
Definition joint:=And Joint.joint extra.
Lemma small:bounded joint.
Proof. apply bounded_and;[apply bounded_and;[apply Trace.small|apply Joint.small]|].
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply Reserve.bounded_typed]. Qed.
Lemma branch_sub z c j a f:subst_formula f(branch z c j a)=branch(st f z)(st f c)(st f j)(fun i=>st f(a i)).
Proof. unfold branch;cbn [subst_formula];rewrite Joint.ej_sub,Reserve.applied;reflexivity. Qed.
Lemma applied z c j f:subst_formula f(property z c j)=property(st f z)(st f c)(st f j).
Proof. unfold property;rewrite ArithmeticUniversalBlocks.block_subst,branch_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma components z c j:packet joint z c j=And(packet Joint.joint z c j)(property z c j).
Proof. unfold packet,joint,extra;cbn [subst_formula];rewrite applied;reflexivity. Qed.

Theorem grow G z out d D T p c (size:le G z out)(cap:le G p c)
 (old:derives G(Reserve.typed z d D T p)):derives G(Reserve.typed out d D T c).
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ old);intros J f move inner room rows.
 rewrite Reserve.moved. apply(Reserve.put _ _ _ _ _ _ inner(transitive _ _ _ _ room(move _ size))).
 eapply(Packet.read _ _ _ _ _ _ _ rows);intros I g mv a fits data.
 rewrite Packet.moved. apply(Packet.put _ _ _ _ _ _ a fits).
 apply and_intro;[exact(and_left _ _ _ data)|]. apply and_intro;[exact(and_left _ _ _(and_right _ _ _ data))|].
 exact(Side.height _ _ _ _ _ _ _ _ (mv _ (move _ cap))(and_right _ _ _(and_right _ _ _ data))).
Qed.

Lemma align G z p d D A d' D' A' (ed:derives G(Eq d d'))(eD:derives G(Eq D D'))(eA:derives G(Eq A A'))
 (has:derives G(Reserve.typed z d D A p)):derives G(Reserve.typed z d' D' A' p).
Proof.
 pose proof(eq_subst G d d'(Reserve.typed(shift_term z)(Var 0)(shift_term D)(shift_term A)(shift_term p)))as first.
 pose proof(eq_subst G D D'(Reserve.typed(shift_term z)(shift_term d')(Var 0)(shift_term A)(shift_term p)))as second.
 pose proof(eq_subst G A A'(Reserve.typed(shift_term z)(shift_term d')(shift_term D')(Var 0)(shift_term p)))as third.
 unfold inst in first,second,third;rewrite !Reserve.applied,!instantiate_shift_term in first,second,third.
 exact(third eA(second eD(first ed has))).
Qed.

Theorem put G z c d D l r A (sides:derives G(packet Joint.joint z c(ej d D l r A)))
 (formed:derives G(Reserve.typed z d D A c)):derives G(packet joint z c(ej d D l r A)).
Proof.
 rewrite components;apply and_intro;[exact sides|].
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G z F);
    pose proof(here C F)as E end.
 match type of E with derives ?K _ => change(derives K (Eq(ej(up 5 d)(up 5 D)(up 5 l)(up 5 r)(up 5 A))(ej(Var 0)(Var 1)(Var 2)(Var 3)(Var 4))))in E end.
 destruct(ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ E)as [ed [eD [el [er eA]]]].
 pose proof(m _ formed)as old;rewrite Reserve.moved in old.
 exact(align _ _ _ _ _ _ _ _ _ ed eD eA old).
Qed.

Theorem read G z c d D l r A W R (width:le G W z)
 (row:derives G(fact R(Succ W)Tree[c;ej d D l r A]))(has:derives G(packet joint z c(ej d D l r A))):
 derives G(Reserve.typed z d D A c).
Proof.
 rewrite components in has. pose(a:=fun i=>nth i[d;D;l;r;A]Zero).
 pose proof(Workspace.field _ _ _ _ _ 1 row)as label;cbn[nth]in label.
 assert(fit:forall i,i<5->le G(a i)z).
 { intros [|[|[|[|[|i]]]]] idx;try lia;unfold a;cbn[nth].
   all:eapply transitive;[|exact width];unfold ej,unary in label;PacketRows.component label. }
 pose(all:=ArithmeticUniversalBlocks.assigned 5 G z _ a fit(and_right _ _ _ has)).
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in all.
 exact(imp_elim _ _ _ all(eq_reflexivity _ _)).
Qed.
Print Assumptions grow.
Print Assumptions put.
Print Assumptions read.
