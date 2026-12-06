(** One fixed trace/count carrier covers actual certificate budgets and
    intermediate envelopes. No enclosing table is fed back into its own bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticHeadReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceBounds ArithmeticReadbackTraceEnlargementBounds
 ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput.
Module ArithmeticReadbackTraceBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope.
Definition cap B:=Exp (exponent B B).
Definition trace_limit B:=ArithmeticReadbackTraceEnlargementBounds.limit (cap B) (exponent B B).
Definition cost_limit B:=ArithmeticReadbackCostOutput.limit (cap B).
Definition budget q j:=Succ (Add q j).
Lemma cap_rename B f : rename_term f (cap B)=cap (rename_term f B).
Proof. unfold cap;cbn [rename_term];rewrite exponent_rename;reflexivity. Qed.
Lemma cap_subst B f : subst_term f (cap B)=cap (subst_term f B).
Proof. unfold cap;cbn [subst_term];rewrite exponent_subst;reflexivity. Qed.
Lemma trace_limit_rename B f : rename_term f (trace_limit B)=trace_limit (rename_term f B).
Proof. unfold trace_limit;rewrite ArithmeticReadbackTraceEnlargementBounds.limit_rename,cap_rename,exponent_rename;reflexivity. Qed.
Lemma trace_limit_subst B f : subst_term f (trace_limit B)=trace_limit (subst_term f B).
Proof. unfold trace_limit;rewrite ArithmeticReadbackTraceEnlargementBounds.limit_subst,cap_subst,exponent_subst;reflexivity. Qed.
Lemma cost_limit_rename B f : rename_term f (cost_limit B)=cost_limit (rename_term f B).
Proof. unfold cost_limit;rewrite ArithmeticReadbackCostOutput.limit_rename,cap_rename;reflexivity. Qed.
Lemma cost_limit_subst B f : subst_term f (cost_limit B)=cost_limit (subst_term f B).
Proof. unfold cost_limit;rewrite ArithmeticReadbackCostOutput.limit_subst,cap_subst;reflexivity. Qed.
Definition trace_query_monotone G normal X Y e f (HX:derives G (Le X Y)) (HE:derives G (Le e f)) :
 derives G (Le (ArithmeticReadbackTraceProgram.query normal e X X X X) (ArithmeticReadbackTraceProgram.query normal f Y Y Y Y)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HE|]].
 apply pair_monotone;[exact HX|apply pair_monotone;[exact HX|apply pair_monotone;[exact HX|apply pair_monotone;[exact HX|apply reflexive]]]]. Defined.
Definition limit_monotone G D E b c (HD:derives G (Le D E)) (HB:derives G (Le b c)) :
 derives G (Le (ArithmeticReadbackTraceEnlargementBounds.limit D b) (ArithmeticReadbackTraceEnlargementBounds.limit E c)).
Proof. apply ArithmeticAdditionOrder.monotone;apply trace_query_monotone;first
 [apply ArithmeticAdditionOrder.monotone;[apply ArithmeticExponentLaws.monotone;exact HB|exact HD]|exact HB]. Defined.
Definition certificate_bound G B j d (HJ:derives G (Le j B)) (HD:derives G (envelope (exponent B j) d)) : derives G (Le d (cap B)).
Proof. eapply transitive;[apply extend_right|]. eapply enlarge;[apply monotone;exact HJ|exact HD]. Defined.
Definition cap_cover G B : derives G (Le B (cap B)).
Proof. exact (certificate_bound G B B B (reflexive G B) (input G B B B (reflexive G B))). Defined.
Definition enlargement_room G B i W (HI:derives G (Le i B)) (HC:derives G (Le (trace_limit B) W)) :
 derives G (Le (ArithmeticReadbackTraceEnlargementBounds.limit (cap B) (exponent B i)) W).
Proof. eapply transitive;[apply limit_monotone;[apply reflexive|apply monotone;exact HI]|exact HC]. Defined.
Definition trace_head G B normal i j W n t d u
 (HI:derives G (Le i B)) (HJ:derives G (Le j B)) (HC:derives G (Le (trace_limit B) W))
 (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent B i) n t u))
 (HD:derives G (envelope (exponent B j) d)) :
 derives G (Le (ArithmeticReadbackTraceProgram.query normal (exponent B i) n t d u) W).
Proof. eapply ArithmeticReadbackTraceEnlargementBounds.head_bound;
 [exact (enlargement_room G B i W HI HC)|exact (certificate_bound G B j d HJ HD)|exact BG]. Defined.
Definition cost_head G B normal W d j (HC:derives G (Le (cost_limit B) W))
 (HD:derives G (Le d (cap B))) (HJ:derives G (Le j B)) :
 derives G (Le (ArithmeticReadbackCostProgram.query normal d j) W).
Proof. eapply transitive;[|exact HC]. eapply transitive with (t:=ArithmeticReadbackCostProgram.query normal (cap B) (cap B)).
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HD|apply pair_monotone;[eapply transitive;[exact HJ|apply cap_cover]|apply reflexive]]].
 - destruct normal;[apply extend_right|apply extend_left].
Defined.
Definition budget_base G q j : derives G (Le (Succ q) (budget q j)).
Proof. apply successor_monotone,extend_right. Defined.
Definition budget_successor G q j : derives G (Eq (budget q (Succ j)) (Succ (budget q j))).
Proof. apply successor;apply arithmetic,addition_successor. Defined.
Definition budget_monotone G q i j (HI:derives G (Le i j)) : derives G (Le (budget q i) (budget q j)).
Proof. apply successor_monotone,ArithmeticAdditionOrder.right_monotone,HI. Defined.
End ArithmeticReadbackTraceBudget.
Print Assumptions ArithmeticReadbackTraceBudget.limit_monotone.
Print Assumptions ArithmeticReadbackTraceBudget.trace_head.
Print Assumptions ArithmeticReadbackTraceBudget.cost_head.
