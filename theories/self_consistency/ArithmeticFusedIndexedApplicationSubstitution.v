(** Keep the substituted open classifier in the same low table after
    arbitrary insertion. Its code bound depends on the current normal
    operand and codomain, independently of the number of preceding edges. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetOperations ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticModelCarrier
 ArithmeticSubstitutionModelRecovery ArithmeticScopeModelRecovery ArithmeticScopeCarrier.
Module ArithmeticFusedIndexedApplicationSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Module S0:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Module T:=ArithmeticOffsetSubstitutionCarrier.ArithmeticOffsetSubstitutionCarrier.
Module R:=ArithmeticSubstitutionModelRecovery.ArithmeticSubstitutionModelRecovery.
Local Abbreviation src q op xs:=(fact (Q.src_original q) (Succ (Q.src_bound q)) op xs).
Local Abbreviation sc q n u:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) Scope [n;u]).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Definition scope_size w:=ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Add w (R.size w))).
Definition step G q w X n k u B s u' B' s' (p:=Q.substitutions q) (d:=Q.amount q) (n':=Add n d)
 (m:derives G (ArithmeticTypingOffsetSetup.conditions q)) (small:derives G (model (R.size w) X (Succ (R.size w))))
 (fc:derives G (Le (R.size w) (Q.src_bound q))) (fs:derives G (Le (scope_size w) (Q.src_bound q)))
 (hk:derives G (Le k n)) (old:derives G (src q Substitute [Zero;u;B;s])) (rs:derives G (src q Scope [n;s]))
 (su:derives G (sc q n u)) (sb:derives G (sc q (Succ n) B))
 (ou:derives G (off q k d u u')) (ob:derives G (off q (Succ k) d B B')) (os:derives G (off q k d s s'))
 (bn:derives G (Le n' w)) (bu:derives G (Le u' w)) (bb:derives G (Le B' w)):
 derives G (And (src q Substitute [Zero;u';B';s']) (And (src q Scope [n';s']) (Le s' (R.size w)))).
Proof.
 pose proof (M.substitution_conditions _ _ m) as ms. pose proof (M.amount_input_bound _ _ m) as hd.
 pose proof (M.old_scope_fact _ _ Scope _ m rs) as ss.
 pose proof (ArithmeticTypingOffsetOperations.application_substitution G q n k u B s u' B' s' m hk sb su ss old ou ob os) as high.
 pose proof (T.offset_scope G p n k d u u' ms hd hk (M.scope_input_fact _ _ Scope _ m su) ou) as ua.
 pose proof (T.body_scope G p n k d B B' ms hd hk (M.scope_input_fact _ _ Scope _ m sb) ob) as ba.
 pose proof (T.offset_scope G p n k d s s' ms hd hk (M.scope_input_fact _ _ Scope _ m ss) os) as sa.
 pose proof (S0.raw_source_model _ _ ms) as source. pose proof (M.target_original _ _ m) as target.
 assert (upscope:derives G (Le (S0.raw_source_bound p) (Q.out_bound q))).
 { eapply transitive;[exact (T.raw_to_shift _ _ ms)|eapply transitive;[exact (T.shift_to_target _ _ ms)|apply ArithmeticTypingOffsetSetup.substitution_capacity;exact m]]. }
 pose proof (R.recover G _ _ (R.size w) X w n' Zero u' B' s' target small (reflexive _ _) (zero _ _)
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope _ upscope source target ba)
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope _ upscope source target ua) high bn bb bu) as fresh.
 pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ Substitute [Zero;u';B';s'] 3 fresh)) as braw.
 pose proof (ArithmeticTypingOffsetSetup.source_original _ _ m) as low.
 apply and_intro;[exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ Substitute _ fc small low fresh)|apply and_intro;[|exact braw]].
 eapply (ArithmeticScopeModelRecovery.from_fields _ _ _ _ _ (Add w (R.size w)) n' s' source low fs sa).
 - eapply transitive;[exact bn|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[exact braw|apply ArithmeticDigitBounds.extend_left].
Defined.
End ArithmeticFusedIndexedApplicationSubstitution.
Print Assumptions ArithmeticFusedIndexedApplicationSubstitution.step.
