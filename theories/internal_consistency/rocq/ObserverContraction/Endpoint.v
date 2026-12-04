(** Uniform forward beta contraction with one EA-constructed receiving table.
    The width depends only on the original checker and observer widths. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticExponentLaws
 ArithmeticCallEnvelope ArithmeticEnvironmentLiftBudget ArithmeticBinaryConstructors.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources ForwardBank.
From ObserverSubstitution Require ForwardBudget.
From ObserverExpansion Require Rows.
From ObserverContraction Require Contract.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Definition base W V:=pair_term W V.
Definition width W V:=let B:=base W V in ceiling (Tables W Zero B Zero Zero Zero B).
Lemma width_ren W V f:rename_term f (width W V)=width (rename_term f W) (rename_term f V).
Proof. reflexivity. Qed.
Definition output W R V a E y q:=BEx (ArithmeticFiniteSetActions.capacity (Succ (width W V)))
 (And (ObservationProgram.model (sh (width W V)) (sh R) (Succ (sh W)) (Var 0))
 (found (sh (width W V)) (Var 0) (sh a) (sh E) (sh y) (sh q))).
Theorem at_width G W R V H T K a E A b u y q d
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (dest:derives G (ObservationProgram.model T R (Succ W) K)) (room:derives G (Le (width W V) T))
 (cut:derives G (fact R (Succ W) Substitute [Zero;u;b;y]))
 (seen:derives G (observes V H a E (binary TApp (binary TLam A b) u) q d)):
 derives G (found T K a E y q).
Proof.
 pose (B:=base W V). pose (P:=Tables W R V H T K B).
 assert (wfit:derives G (Le W B)) by (apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound).
 assert (vfit:derives G (Le V B)) by (apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound).
 eapply (Contract.contract G P _ _ _ _ _ _ _ d);[|exact cut|exact seen].
 apply and_intro;[unfold models;repeat apply and_intro;first [exact raw|exact obs|exact dest|exact wfit|exact vfit|idtac]|exact room].
 eapply transitive;[|exact room]. apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,ArithmeticEnvironmentLiftBudget.monotone,vfit.
Qed.
Theorem construct G W R V H a E A b u y q d
 (raw:derives G (model W R (Succ W))) (obs:derives G (ObservationProgram.model V R (Succ W) H))
 (cut:derives G (fact R (Succ W) Substitute [Zero;u;b;y]))
 (seen:derives G (observes V H a E (binary TApp (binary TLam A b) u) q d)):
 derives G (output W R V a E y q).
Proof.
 unfold output;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ObservationProgram.build_table G (width W V) R (Succ W))].
 apply and_intro;[apply here|]. match goal with |-derives (?mat::_) _=>
 pose (mv:=Rows.under_block 1 G (ArithmeticFiniteSetActions.capacity (Succ (width W V))) mat) end.
 eapply (at_width _ (sh W) (sh R) (sh V) (sh H) _ _ _ _ (sh A) (sh b) (sh u) _ _ (sh d)).
 - pose proof (mv _ raw) as h;rewrite model_rename in h;exact h.
 - pose proof (mv _ obs) as h;rewrite ArgumentSelection.model_rename in h;exact h.
 - apply here.
 - apply reflexive.
 - pose proof (mv _ cut) as h;rewrite fact_rename in h;exact h.
 - pose proof (mv _ seen) as h;unfold observes in h;rewrite fact_rename in h;exact h.
Qed.
Definition sentence:=let W:=Var 11 in let R:=Var 10 in let V:=Var 9 in let H:=Var 8 in
 let a:=Var 7 in let E:=Var 6 in let A:=Var 5 in let b:=Var 4 in let u:=Var 3 in
 let y:=Var 2 in let q:=Var 1 in let d:=Var 0 in Nat.iter 12 All
 (Imp (model W R (Succ W)) (Imp (ObservationProgram.model V R (Succ W) H)
 (Imp (fact R (Succ W) Substitute [Zero;u;b;y]) (Imp (observes V H a E (binary TApp (binary TLam A b) u) q d)
 (output W R V a E y q))))).
Theorem universal:derives [] sentence.
Proof. do 12 apply all_intro;do 4 apply imp_intro;eapply construct;
 first [apply here|apply under,here|do 2 apply under;apply here|do 3 apply under;apply here].
Qed.
Print Assumptions at_width.
Print Assumptions universal.
