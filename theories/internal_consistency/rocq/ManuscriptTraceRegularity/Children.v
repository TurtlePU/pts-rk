(** Read the proofs in the ordered child list of the source induction.
    Pair injectivity identifies the witness key with the physical slot. *)
From Stdlib Require Import List.
From SourceInduction Require Assembler PacketSchedule LiteralChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticEquality
 ArithmeticFormulaActions ArithmeticFactTransport ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Definition rows n P W R z p tail j js:=
 And(tree W R p j)(And(PacketSchedule.packet P z p j)(LiteralChildren.slots n P W R z tail js)).
Lemma rows_ren n P W R z p tail j js f:rename_formula f(rows n P W R z p tail j js)=
 rows n P(rn f W)(rn f R)(rn f z)(rn f p)(rn f tail)(rn f j)(map(rn f)js).
Proof. unfold rows;cbn [rename_formula];rewrite fact_rename,PacketSchedule.packet_ren,LiteralChildren.slots_ren;reflexivity. Qed.
Lemma packet_key G P z p k j (eq:derives G(Eq p k))(old:derives G(PacketSchedule.packet P z p j)):
 derives G(PacketSchedule.packet P z k j).
Proof.
 pose(use:=eq_subst G p k (PacketSchedule.packet P(sh z)(Var 0)(sh j))eq).
 unfold inst in use;rewrite !PacketSchedule.packet_sub,!instantiate_shift_term in use;exact(use old).
Qed.
Lemma slots_key G n P W R z t u js(eq:derives G(Eq t u))(old:derives G(LiteralChildren.slots n P W R z t js)):
 derives G(LiteralChildren.slots n P W R z u js).
Proof.
 pose(use:=eq_subst G t u (LiteralChildren.slots n P(sh W)(sh R)(sh z)(Var 0)(map sh js))eq).
 unfold inst in use;rewrite !LiteralChildren.slots_sub,!instantiate_shift_term,!map_map in use.
 assert(id:forall v,map(fun x=>subst_term(replace_zero v)(sh x))js=js).
 { intros v;rewrite <-(map_id js)at 2;apply map_ext;apply instantiate_shift_term. }
 rewrite !id in use;exact(use old).
Qed.
Theorem next G n P W R z p tail j js cs
 (physical:derives G(Eq cs(pair_term p tail)))
 (listrow:derives G(LiteralChildren.slots(S n)P W R z cs(j::js))):derives G(rows n P W R z p tail j js).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact listrow].
 match goal with |-derives (?A::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G W A);
 pose(data:=here C A)end.
 unfold ArithmeticQuantifierBlocks.raise;rewrite rows_ren.
 pose proof(m _ physical)as eq;cbn[rename_formula]in eq;rewrite ArithmeticCallSyntax.pair_rename in eq.
 pose(join:=transitivity _ _ _ _ (and_left _ _ _ data)eq).
 pose(split:=imp_elim _ _ _ (ArithmeticPairDeductions.injective _ _ _ _ _)join).
 pose(head:=and_left _ _ _ split);pose(tail_eq:=and_right _ _ _ split).
 pose(cell:=and_right _ _ _ data).
 apply and_intro;[eapply two_equal;[exact head|apply eq_reflexivity|exact(and_left _ _ _ cell)]|].
 apply and_intro;[eapply packet_key;[exact head|exact(and_left _ _ _(and_right _ _ _ cell))]|
 eapply slots_key;[exact tail_eq|exact(and_right _ _ _(and_right _ _ _ cell))]].
Qed.
Print Assumptions next.
