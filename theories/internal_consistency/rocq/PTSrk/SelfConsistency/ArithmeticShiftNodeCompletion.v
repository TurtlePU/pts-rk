(** Construct the missing insertion edge at annotated binary nodes, with
    every recursive target query bounded by the new parent query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeChainSyntax ArithmeticShiftNodeChain ArithmeticShiftNodeSquare
  ArithmeticShiftCompletionSyntax ArithmeticShiftConstructors ArithmeticShiftCallBounds.
Module ArithmeticShiftNodeCompletion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticShiftCompletionSyntax.ArithmeticShiftCompletionSyntax ArithmeticShiftNodeChainSyntax.ArithmeticShiftNodeChainSyntax.
Definition values_complete G q W T j k a b u v x y z w s t (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (point q T (Succ W) j k a b u x y z w))
  (HR:derives G (ArithmeticShiftNodeView.point q T (Succ W) k a b v s t))
  (HC:derives G (Le (invoke Shift [Succ j;v;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;v;u]).
Proof.
  assert (Hroot:derives G (Le (invoke Shift [Succ j;binary (tag q) s t;binary (tag q) z w]) W)).
  { eapply (left_equality _ (invoke Shift [Succ j;v;u]));[apply call_equal|exact HC].
    split;[apply eq_reflexivity|split;[exact (and_left _ _ _ HR)|split;[exact (and_left _ _ _ HL)|exact tt]]]. }
  eapply (transport _ _ _ _ [Succ j;binary (tag q) s t;binary (tag q) z w]).
  - split;[apply eq_reflexivity|split;[apply symmetry;exact (and_left _ _ _ HR)|
      split;[apply symmetry;exact (and_left _ _ _ HL)|exact tt]]].
  - eapply ArithmeticShiftConstructors.node;[exact HM| | |exact Hroot].
    + eapply use_at;[exact HA|exact HK|exact (and_left _ _ _ (and_right _ _ _ HL))|
        exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL))))|
        exact (and_left _ _ _ (and_right _ _ _ HR))|].
      eapply transitive;[apply ArithmeticShiftCallBounds.first_call|exact Hroot].
    + rewrite ArithmeticShiftNodeSquare.next_succ.
      eapply use_at;[exact HB| |exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))|
        exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL))))|
        exact (and_right _ _ _ (and_right _ _ _ HR))|].
      * destruct q;try apply successor_monotone;exact HK.
      * rewrite <-ArithmeticShiftNodeSquare.next_succ.
        eapply transitive;[apply ArithmeticShiftCallBounds.second_call|exact Hroot].
Defined.
Definition complete_right G q W T j k a b u v x y z w (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (point q T (Succ W) j k a b u x y z w))
  (HR:derives G (ArithmeticShiftNodeView.result q W T k a b v))
  (HC:derives G (Le (invoke Shift [Succ j;v;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;v;u]).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HK) as Hcut.
  pose proof (push 2 W G _ HA) as Hfirst;unfold raise in Hfirst;rewrite at_rename in Hfirst.
  pose proof (push 2 W G _ HB) as Hsecond;unfold raise in Hsecond;rewrite at_rename in Hsecond.
  pose proof (push 2 W G _ HL) as Hleft;unfold raise in Hleft;rewrite point_rename in Hleft.
  pose proof (push 2 W G _ HC) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold ArithmeticShiftNodeView.result in HR;eapply eliminate;[|exact HR].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply values_complete;[apply under;exact Hmodel|apply under;exact Hcut|apply under;exact Hfirst|
    apply under;exact Hsecond|apply under;exact Hleft|apply here|apply under;exact Hbound].
Defined.
Definition complete_results G q W T j k a b u v (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (result q W T j k a b u)) (HR:derives G (ArithmeticShiftNodeView.result q W T k a b v))
  (HC:derives G (Le (invoke Shift [Succ j;v;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;v;u]).
Proof.
  pose proof (push 4 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 W G _ HK) as Hcut.
  pose proof (push 4 W G _ HA) as Hfirst;unfold raise in Hfirst;rewrite at_rename in Hfirst.
  pose proof (push 4 W G _ HB) as Hsecond;unfold raise in Hsecond;rewrite at_rename in Hsecond.
  pose proof (push 4 W G _ HR) as Hright;unfold raise in Hright;rewrite ArithmeticShiftNodeView.result_rename in Hright.
  pose proof (push 4 W G _ HC) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold result in HL;eapply eliminate;[|exact HL].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply complete_right;[apply under;exact Hmodel|apply under;exact Hcut|apply under;exact Hfirst|
    apply under;exact Hsecond|apply here|apply under;exact Hright|apply under;exact Hbound].
Defined.
Definition node_complete G q W T j k a b x v u (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (H1:derives G (fact T (Succ W) Shift [j;binary (tag q) a b;x])) (H2:derives G (fact T (Succ W) Shift [k;x;u]))
  (H3:derives G (fact T (Succ W) Shift [k;binary (tag q) a b;v]))
  (HC:derives G (Le (invoke Shift [Succ j;v;u]) W)) : derives G (fact T (Succ W) Shift [Succ j;v;u]).
Proof.
  eapply complete_results;[exact HM|exact HK|exact HA|exact HB| | |exact HC].
  - eapply ArithmeticShiftNodeChain.two_shifts;[exact HM|exact H1|exact H2].
  - eapply ArithmeticShiftNodeView.node_view;[exact HM|exact H3].
Defined.
End ArithmeticShiftNodeCompletion.
Print Assumptions ArithmeticShiftNodeCompletion.node_complete.
