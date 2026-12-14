(** Bounded universal construction conclusions for every relevant source rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportBinders ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionSource ArithmeticWorkerConstructionLeaves ArithmeticWorkerConstructionBinder ArithmeticWorkerConstructionApplication ArithmeticWorkerConstructionNeutral ArithmeticWorkerConstructionBeta ArithmeticWorkerConstructionSubstitution.
Module ArithmeticWorkerConstructionRanges.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionSource.ArithmeticWorkerConstructionSource.
Ltac carry d := refine (weaken _ _ _ _ d);let x:=fresh "formula_arg" in let hx:=fresh "member_arg" in intros x hx;cbn [map In] in *;tauto.
Definition sort_range G mode P r n E a
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TSort a;unary TSort a]))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 : derives G (replace_range mode P r n E (unary TSort a) (unary TSort a)).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold replace_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionLeaves.sort _ mode (up_parameters 3 P));
 [carry PHM|carry PHF|carry PHS|apply under,under,under,here|carry V1|apply here].
Defined.
Definition variable_range G mode P r n E a i u
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TVar a;u]))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 : derives G (replace_range mode P r n E (unary TVar a) u).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite fact_rename in PHN;cbn [map rename_term] in PHN;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHN;cbn [rename_term] in PHN.
 pose proof (push 3 (range_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite fact_rename in PHG;cbn [map rename_term] in PHG;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHG;cbn [rename_term] in PHG.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold replace_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionLeaves.variable _ mode (up_parameters 3 P));
 [carry PHM|carry PHF|carry PHN|carry PHG|apply under,under,under,here|carry V1|carry V0|apply under,here|apply here].
Defined.
Definition binder_range G mode P lam r n E X a b a' b'
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary (tag (binder_node lam)) a b;binary (tag (binder_node lam)) a' b']))
 (IA:derives G (replace_result P r n E a a'))
 (IB:derives G (replace_result P r (Succ n) (lifted X) b b'))
 (OS:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (BX:derives G (Le (lifted X) (worker_bound P)))
 (NE:derives G (source_environment P n E))
 : derives G (replace_range mode P r n E (binary (tag (binder_node lam)) a b) (binary (tag (binder_node lam)) a' b')).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite replace_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIA;cbn [rename_term] in PIA.
 pose proof (push 3 (range_bound P) G _ IB) as PIB;unfold raise in PIB;rewrite replace_result_rename in PIB;cbn [map rename_term] in PIB;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIB;cbn [rename_term] in PIB.
 pose proof (push 3 (range_bound P) G _ OS) as POS;unfold raise in POS;rewrite fact_rename in POS;cbn [map rename_term] in POS;rewrite ?binary_rename,?unary_rename,?lifted_rename in POS;cbn [rename_term] in POS.
 pose proof (push 3 (range_bound P) G _ BX) as PBX;unfold raise in PBX;cbn [rename_formula] in PBX;cbn [map rename_term] in PBX;rewrite ?binary_rename,?unary_rename,?lifted_rename in PBX;cbn [rename_term] in PBX.
 pose proof (push 3 (range_bound P) G _ NE) as PNE;unfold raise in PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNE;cbn [rename_term] in PNE.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold replace_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionBinder.construct _ mode (up_parameters 3 P) lam);
 [carry PHM|carry PHF|carry PIA|carry PIB|carry POS|carry PBX|carry PNE|apply under,under,under,here|carry V0|apply under,under,here|apply under,here|apply here].
Defined.
Definition application_range G mode P r n E f u f' u' v
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;binary TApp f u;v]))
 (OF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
 (OU:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
 (IF:derives G (replace_result P r n E f f'))
 (IU:derives G (replace_result P r n E u u'))
 (IA:derives G (apply_result P r n f' u' v))
 (NE:derives G (source_environment P n E))
 : derives G (replace_range mode P r n E (binary TApp f u) v).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ OF) as POF;unfold raise in POF;rewrite fact_rename in POF;cbn [map rename_term] in POF;rewrite ?binary_rename,?unary_rename,?lifted_rename in POF;cbn [rename_term] in POF.
 pose proof (push 3 (range_bound P) G _ OU) as POU;unfold raise in POU;rewrite fact_rename in POU;cbn [map rename_term] in POU;rewrite ?binary_rename,?unary_rename,?lifted_rename in POU;cbn [rename_term] in POU.
 pose proof (push 3 (range_bound P) G _ IF) as PIF;unfold raise in PIF;rewrite replace_result_rename in PIF;cbn [map rename_term] in PIF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIF;cbn [rename_term] in PIF.
 pose proof (push 3 (range_bound P) G _ IU) as PIU;unfold raise in PIU;rewrite replace_result_rename in PIU;cbn [map rename_term] in PIU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIU;cbn [rename_term] in PIU.
 pose proof (push 3 (range_bound P) G _ IA) as PIA;unfold raise in PIA;rewrite apply_result_rename in PIA;cbn [map rename_term] in PIA;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIA;cbn [rename_term] in PIA.
 pose proof (push 3 (range_bound P) G _ NE) as PNE;unfold raise in PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNE;cbn [rename_term] in PNE.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold replace_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionApplication.construct _ mode (up_parameters 3 P));
 [carry PHM|carry PHF|carry POF|carry POU|carry PIF|carry PIU|carry PIA|carry PNE|apply under,under,under,here|carry V0|apply under,under,here|apply under,here|apply here].
Defined.
Definition neutral_range G P q r n f u
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;unary (kind_tag q) f;u;binary TApp (unary (kind_tag q) f) u]))
 (NF:derives G (normal P n (unary (kind_tag q) f)))
 (NU:derives G (normal P n u))
 : derives G (apply_range P r n (unary (kind_tag q) f) u (binary TApp (unary (kind_tag q) f) u)).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ NF) as PNF;unfold raise in PNF;rewrite normal_rename in PNF;cbn [map rename_term] in PNF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNF;cbn [rename_term] in PNF.
 pose proof (push 3 (range_bound P) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNU;cbn [rename_term] in PNU.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold apply_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionNeutral.construct _ (up_parameters 3 P) q);
 [carry PHM|carry PHF|carry PNF|carry PNU|apply under,under,here|carry V1|carry V0|apply under,here|apply here].
Defined.
Definition beta_range G P r n a t u v
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [Succ r;n;binary TLam a t;u;v]))
 (IH:derives G (substitute_result P r Zero n t u v))
 (NU:derives G (normal P n u))
 : derives G (apply_range P (Succ r) n (binary TLam a t) u v).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ IH) as PIH;unfold raise in PIH;rewrite substitute_result_rename in PIH;cbn [map rename_term] in PIH;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIH;cbn [rename_term] in PIH.
 pose proof (push 3 (range_bound P) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNU;cbn [rename_term] in PNU.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold apply_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionBeta.construct _ (up_parameters 3 P));
 [carry PHM|carry PHF|carry PIH|carry PNU|apply under,under,here|carry V0|apply here|carry V1|apply under,here].
Defined.
Definition substitution_range G P r m n E t u v
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v]))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (IH:derives G (replace_result P r (Add m n) E t v))
 (NU:derives G (normal P n u))
 : derives G (substitute_range P r m n t u v).
Proof.
 pose proof (push 3 (range_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 3 (range_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?unary_rename,?lifted_rename in PHF;cbn [rename_term] in PHF.
 pose proof (push 3 (range_bound P) G _ OP) as POP;unfold raise in POP;rewrite fact_rename in POP;cbn [map rename_term] in POP;rewrite ?binary_rename,?unary_rename,?lifted_rename in POP;cbn [rename_term] in POP.
 pose proof (push 3 (range_bound P) G _ IH) as PIH;unfold raise in PIH;rewrite replace_result_rename in PIH;cbn [map rename_term] in PIH;rewrite ?binary_rename,?unary_rename,?lifted_rename in PIH;cbn [rename_term] in PIH.
 pose proof (push 3 (range_bound P) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU;cbn [map rename_term] in PNU;rewrite ?binary_rename,?unary_rename,?lifted_rename in PNU;cbn [rename_term] in PNU.
 pose proof (variable_bound 3 (range_bound P) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite range_bound_rename in V0.
 pose proof (variable_bound 3 (range_bound P) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite range_bound_rename in V1.
 pose proof (variable_bound 3 (range_bound P) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite range_bound_rename in V2.
 unfold substitute_range;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply imp_intro;apply imp_intro;apply imp_intro;
 unfold up;rewrite ?binary_rename,?unary_rename,?lifted_rename;cbn [rename_term].
 eapply (ArithmeticWorkerConstructionSubstitution.construct _ (up_parameters 3 P));
 [carry PHM|carry PHF|carry POP|carry PIH|carry PNU|apply under,under,under,here|apply under,under,here|carry V1|carry V0|apply under,here|apply here].
Defined.
End ArithmeticWorkerConstructionRanges.
Print Assumptions ArithmeticWorkerConstructionRanges.binder_range.
Print Assumptions ArithmeticWorkerConstructionRanges.application_range.
Print Assumptions ArithmeticWorkerConstructionRanges.substitution_range.
