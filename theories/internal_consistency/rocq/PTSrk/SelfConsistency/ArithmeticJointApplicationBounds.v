(** Bound the actual application worker heads by recursive FIELD bounds.
    The output envelope is separate from the destination model carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticContextInsertionSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.
Module ArithmeticJointApplicationBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition node M:=binary TApp M M.
Definition apply_limit M:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [M;M;M;M;node M].
Definition replace_limit M:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [M;M;M;node M;node M].
Definition limit M:=Add (apply_limit M) (replace_limit M).
Lemma node_rename M rho : rename_term rho (node M)=node (rename_term rho M).
Proof. apply binary_rename. Qed.
Lemma node_subst M sigma : subst_term sigma (node M)=node (subst_term sigma M).
Proof. apply ArithmeticContextInsertionSyntax.binary_subst. Qed.
Lemma limit_rename M rho : rename_term rho (limit M)=limit (rename_term rho M).
Proof. unfold limit,apply_limit,replace_limit,ArithmeticHereditaryProgram.query;cbn [rename_term];
 rewrite !invoke_rename;cbn [map];rewrite node_rename;reflexivity. Qed.
Lemma limit_subst M sigma : subst_term sigma (limit M)=limit (subst_term sigma M).
Proof. unfold limit,apply_limit,replace_limit,ArithmeticHereditaryProgram.query;cbn [subst_term];
 rewrite !invoke_subst;cbn [map];rewrite node_subst;reflexivity. Qed.
Definition node_cover G M : derives G (Le M (node M)).
Proof. apply forget_successor,first_bound. Defined.
Definition node_bound G M f u (HF:derives G (Le f M)) (HU:derives G (Le u M)) :
 derives G (Le (binary TApp f u) (node M)).
Proof. unfold node,binary,unary;apply pair_monotone;[apply reflexive|apply pair_monotone;assumption]. Defined.
Definition apply_cover G M : derives G (Le (apply_limit M) (limit M)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition replace_cover G M : derives G (Le (replace_limit M) (limit M)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition output_cover G M : derives G (Le (node M) (limit M)).
Proof. eapply transitive;[exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply)
 [M;M;M;M;node M] 4)|apply apply_cover]. Defined.
Definition apply_bound G M r n f u v
 (HR:derives G (Le r M)) (HN:derives G (Le n M)) (HF:derives G (Le f M))
 (HU:derives G (Le u M)) (HV:derives G (Le v (node M))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [r;n;f;u;v]) (limit M)).
Proof. eapply transitive;[|apply apply_cover].
 unfold apply_limit,ArithmeticHereditaryProgram.query,invoke;apply pair_monotone;[apply reflexive|].
 do 5 (apply pair_monotone;[assumption|]);apply reflexive. Defined.
Definition replace_bound G M r n E f u v
 (HR:derives G (Le r M)) (HN:derives G (Le n M)) (HE:derives G (Le E M))
 (HF:derives G (Le f M)) (HU:derives G (Le u M)) (HV:derives G (Le v (node M))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;binary TApp f u;v]) (limit M)).
Proof. eapply transitive;[|apply replace_cover].
 unfold replace_limit,ArithmeticHereditaryProgram.query,invoke;apply pair_monotone;[apply reflexive|].
 do 3 (apply pair_monotone;[assumption|]);apply pair_monotone;[apply node_bound;assumption|].
 apply pair_monotone;[exact HV|apply reflexive]. Defined.
Definition worker_field G P op xs i
 (HF:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) op xs)) :
 derives G (Le (nth i xs Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot op) xs i HF). Defined.
Definition neutral G P r n E f u F U
 (HF:derives G (replaced P r n E f F)) (HU:derives G (replaced P r n E u U)) :
 derives G (And
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [r;n;F;U;binary TApp F U]) (limit (worker_bound P)))
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;binary TApp f u;binary TApp F U]) (limit (worker_bound P)))).
Proof.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;f;F] 0 HF) as HR.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;f;F] 1 HF) as HN.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;f;F] 2 HF) as HE.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;f;F] 3 HF) as Hf.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;f;F] 4 HF) as Hf'.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;u;U] 3 HU) as Hu.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [r;n;E;u;U] 4 HU) as Hu'.
 apply and_intro;[apply apply_bound|apply replace_bound];try assumption;apply node_bound;assumption.
Defined.
Definition beta G P q n E f u A t U v
 (HF:derives G (replaced P (Succ q) n E f (binary TLam A t)))
 (HU:derives G (replaced P (Succ q) n E u U))
 (HS:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P))
  ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;t;U;v])) :
 derives G (And
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [Succ q;n;binary TLam A t;U;v]) (limit (worker_bound P)))
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp f u;v]) (limit (worker_bound P)))).
Proof.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;f;binary TLam A t] 0 HF) as HR.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;f;binary TLam A t] 1 HF) as HN.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;f;binary TLam A t] 2 HF) as HE.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;f;binary TLam A t] 3 HF) as Hf.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;f;binary TLam A t] 4 HF) as Hf'.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;u;U] 3 HU) as Hu.
 pose proof (worker_field G P ArithmeticHereditaryProgram.Replace [Succ q;n;E;u;U] 4 HU) as Hu'.
 pose proof (worker_field G P ArithmeticHereditaryProgram.SubstituteForm [q;Zero;n;t;U;v] 5 HS) as Hv.
 assert (HV:derives G (Le v (node (worker_bound P)))) by (eapply transitive;[exact Hv|apply node_cover]).
 apply and_intro;[apply apply_bound|apply replace_bound];assumption.
Defined.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0)).
Definition tower_bound G M : derives G (Le (limit M) (ArithmeticTermTowerBounds.iterate fixed_height M)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0)) G (fun _=>M) M (fun _=>reflexive G M)) as H.
 rewrite limit_subst in H;exact H.
Defined.
End ArithmeticJointApplicationBounds.
Print Assumptions ArithmeticJointApplicationBounds.neutral.
Print Assumptions ArithmeticJointApplicationBounds.beta.
Print Assumptions ArithmeticJointApplicationBounds.tower_bound.
