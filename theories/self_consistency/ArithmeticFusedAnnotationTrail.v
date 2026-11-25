(** The bounded annotation witness at a vertex carries its own scoped path
    from the strict source premise. Each new edge uses the insertion that
    was supplied for the main path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetSubstitutionSyntax
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedLookupRecovery
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedPathAnnotation ArithmeticFusedAnnotationEdge
 ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticCallSyntax ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticDigitSubstitution ArithmeticFusedFutureGuardedFrame ArithmeticTypedVariable ArithmeticArgumentPruning.
Module ArithmeticFusedAnnotationTrail.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFormulaActions.ArithmeticFormulaActions.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Module E:=ArithmeticFusedAnnotationEdge.ArithmeticFusedAnnotationEdge.
Module B:=ArithmeticWorkerBodyRankOneResult.ArithmeticWorkerBodyRankOneResult.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation ctx P n X:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;X]).
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let J:=constr:(and_right _ _ _ H0) in field J].
Record parameters:=Parameters { world:W.parameters; width:term; nodes:term; nt:term;
 support:term; st:term; base:term; start:term; rank:term }.
Definition action f P W0:=Parameters W0 (f (width P)) (f (nodes P)) (f (nt P))
 (f (support P)) (f (st P)) (f (base P)) (f (start P)) (f (rank P)).
Definition ren f P:=action (rn f) P (W.ren f (world P)).
Definition sub f P:=action (sb f) P (W.sub f (world P)).
Local Abbreviation core P:=(W.core (world P)).
Local Abbreviation code P:=(B.code (width P)).
Definition point P a n D t:=And (A.state (core P) (width P) (nodes P) (nt P) (support P) (st P) n t)
 (H.path (world P) (start P) (node a n D t (sort (rank P)))).
Definition package P a n D:=BEx (code P) (point (ren S P) (shift_term a) (shift_term n) (shift_term D) (Var 0)).
Definition value P a n D:=And (Eq n (Add (base P) a)) (And (ctx (core P) n D) (package P a n D)).
Definition resources P i size:=And (ArithmeticTypingOffsetSetup.conditions (core P))
 (And (A.models (core P) (width P) (nodes P) (nt P) (support P) (st P))
 (And (Le (Add (base P) (W.reach (world P))) (width P))
 (And (fact (Q.src_original (core P)) (Succ (Q.src_bound (core P))) Natural [rank P;i])
 (And (Le (sort (rank P)) (Q.src_bound (core P)))
 (And (Le (invoke Scope [width P;code P]) size)
 (And (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (core P)))
      (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (core P))))))))).

Lemma point_ren P a n D t f:rename_formula f (point P a n D t)=
 point (ren f P) (rn f a) (rn f n) (rn f D) (rn f t).
Proof. unfold point;cbn [rename_formula];rewrite A.state_ren,H.path_ren,H.node_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_sub P a n D t f:subst_formula f (point P a n D t)=
 point (sub f P) (sb f a) (sb f n) (sb f D) (sb f t).
Proof. unfold point;cbn [subst_formula];rewrite A.state_sub,H.path_sub,H.node_sub,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma ren_shift P f:ren (lift_rename f) (ren S P)=ren S (ren f P).
Proof.
 destruct P as [P w N R V T b z r];unfold ren,action;cbn [world width nodes nt support st base start rank].
 f_equal;try apply ArithmeticFormulaActions.rename_shift.
 exact (W.ren_up 1 P f).
Qed.
Lemma sub_shift P f:sub (lift_subst f) (ren S P)=ren S (sub f P).
Proof.
 destruct P as [P w N R V T b z r];unfold ren,sub,action;cbn [world width nodes nt support st base start rank].
 f_equal;try apply ArithmeticDigitSubstitution.lift_shift.
 exact (W.sub_up 1 P f).
Qed.
Lemma inst0 P u:sub (replace_zero u) (ren S P)=P.
Proof.
 destruct P;unfold ren,sub,action;cbn [world width nodes nt support st base start rank].
 f_equal;try apply instantiate_shift_term.
 apply ArithmeticFusedFutureGuardedFrame.parameters_inst.
Qed.
Lemma package_ren P a n D f:rename_formula f (package P a n D)=package (ren f P) (rn f a) (rn f n) (rn f D).
Proof. unfold package,BEx;cbn [rename_formula];rewrite point_ren,ren_shift,?ArithmeticFormulaActions.rename_shift;
 cbn [rename_term];rewrite B.code_rename;reflexivity. Qed.
Lemma package_sub P a n D f:subst_formula f (package P a n D)=package (sub f P) (sb f a) (sb f n) (sb f D).
Proof. unfold package,BEx;cbn [subst_formula];rewrite point_sub,sub_shift,?ArithmeticDigitSubstitution.lift_shift;
 cbn [subst_term];rewrite B.code_subst;reflexivity. Qed.
Lemma value_ren P a n D f:rename_formula f (value P a n D)=value (ren f P) (rn f a) (rn f n) (rn f D).
Proof. unfold value;cbn [rename_formula];rewrite fact_rename,package_ren;reflexivity. Qed.
Lemma value_sub P a n D f:subst_formula f (value P a n D)=value (sub f P) (sb f a) (sb f n) (sb f D).
Proof. unfold value;cbn [subst_formula];rewrite fact_subst,package_sub;reflexivity. Qed.
Lemma value_bounded P a n D:bounded (value P a n D).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_ex,bounded_and;
 [apply A.state_bounded|apply H.path_bounded]]]. Qed.
Lemma resources_ren P i size f:rename_formula f (resources P i size)=resources (ren f P) (rn f i) (rn f size).
Proof.
 unfold resources;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,A.models_ren,fact_rename;
 cbn [rename_term];rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.invoke_rename.
 cbn [map];rewrite B.code_rename,ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename;reflexivity.
Qed.
Definition pack G P a n D t (p:derives G (point P a n D t)):derives G (package P a n D).
Proof.
 apply (ex_intro _ _ t);cbn [inst subst_formula subst_term replace_zero].
 rewrite point_sub,inst0,!instantiate_shift_term.
 apply and_intro;[field (and_left _ _ _ p)|exact p].
Defined.
Definition step_at G P a n D d I k X t u i size
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (core P)))
 (aux:derives G (A.models (core P) (width P) (nodes P) (nt P) (support P) (st P)))
 (p:derives G (point P a n D t)) (sc:derives G (ctx (core P) n D))
 (world0:derives G (W.world (world P) d I n D k X))
 (lookup:derives G (ArithmeticFusedLookupRecovery.result (core P) (Add n d) X))
 (shift:derives G (ArithmeticTypingOffsetOrigin.offset (core P) k d t u))
 (charge:derives G (Le (Add a d) (W.reach (world P))))
 (depth:derives G (Le (Add n d) (width P)))
 (r:derives G (fact (Q.src_original (core P)) (Succ (Q.src_bound (core P))) Natural [rank P;i]))
 (rfit:derives G (Le (sort (rank P)) (Q.src_bound (core P))))
 (size_room:derives G (Le (invoke Scope [width P;code P]) size))
 (scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (Q.src_bound (core P))))
 (normal_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (Q.src_bound (core P)))) :
 derives G (point P (Add a d) (Add n d) X u).
Proof.
 apply and_intro.
 - exact (A.after_world G (world P) (width P) (nodes P) (nt P) (support P) (st P) n D d I k X t u size
     m world0 aux (and_left _ _ _ p) shift depth size_room scope_room normal_room).
 - eapply E.append;[exact (and_right _ _ _ p)|exact charge|eapply E.request;[exact m|exact world0|exact sc|exact r|exact rfit|exact shift]|exact lookup].
Defined.

Definition next G P a n D d I k X t i size
 (m:derives G (resources P i size)) (p:derives G (point P a n D t))
 (depth:derives G (Eq n (Add (base P) a))) (sc:derives G (ctx (core P) n D))
 (ask:derives G (And (W.world (world P) d I n D k X)
                    (ArithmeticFusedLookupRecovery.result (core P) (Add n d) X)))
 (charge:derives G (Le (Add a d) (W.reach (world P)))) : derives G (value P (Add a d) (Add n d) X).
Proof.
 assert (eq:derives G (Eq (Add n d) (Add (base P) (Add a d)))).
 { eapply ArithmeticEquality.transitivity;[apply addition;[exact depth|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative]. }
 assert (pay:derives G (Le (Add n d) (width P))).
 { eapply left_equality;[apply symmetry;exact eq|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|field m]. }
 apply and_intro;[exact eq|apply and_intro;[field (and_right _ _ _ ask)|]].
 pose proof (renaming _ _ S m) as mr;rewrite resources_ren in mr.
 pose proof (renaming _ _ S p) as pr;rewrite point_ren in pr.
 pose proof (renaming _ _ S sc) as sr;rewrite fact_rename in sr.
 pose proof (renaming _ _ S ask) as ar;cbn [rename_formula] in ar;rewrite W.world_ren,ArithmeticFusedLookupRecovery.result_ren in ar.
 pose proof (renaming _ _ S charge) as cr.
 pose proof (renaming _ _ S pay) as br.
 eapply ex_elim;[eapply A.offset_at_world;[field m|field ask|field (and_left _ _ _ p)]|].
 unfold shift_formula;rewrite package_ren;cbn [rename_term].
 apply pack with (t:=Var 0).
 eapply (step_at _ (ren S P) (shift_term a) (shift_term n) (shift_term D) (shift_term d) (shift_term I) (shift_term k)
   (shift_term X) (shift_term t) (Var 0) (shift_term i) (shift_term size));
   first [apply under;field mr|apply under;field ar|apply under;exact pr|apply under;exact sr
     |apply under;exact cr|apply under;exact br|eapply and_right;apply here].
Defined.

Definition step G P a n D d I k X i size
 (m:derives G (resources P i size)) (prev:derives G (value P a n D))
 (ask:derives G (And (W.world (world P) d I n D k X)
                    (ArithmeticFusedLookupRecovery.result (core P) (Add n d) X)))
 (charge:derives G (Le (Add a d) (W.reach (world P)))) : derives G (value P (Add a d) (Add n d) X).
Proof.
 pose proof (renaming _ _ S m) as mr;rewrite resources_ren in mr.
 pose proof (renaming _ _ S prev) as pr;rewrite value_ren in pr.
 pose proof (renaming _ _ S ask) as ar;cbn [rename_formula] in ar;rewrite W.world_ren,ArithmeticFusedLookupRecovery.result_ren in ar.
 pose proof (renaming _ _ S charge) as cr.
 eapply ex_elim;[field prev|].
 unfold shift_formula;rewrite value_ren;cbn [rename_term].
 eapply (next _ (ren S P) (shift_term a) (shift_term n) (shift_term D) (shift_term d) (shift_term I) (shift_term k)
   (shift_term X) (Var 0) (shift_term i) (shift_term size));
   [apply under;exact mr|eapply and_right;apply here|apply under;field pr|apply under;field pr|apply under;exact ar|apply under;exact cr].
Defined.
End ArithmeticFusedAnnotationTrail.
Print Assumptions ArithmeticFusedAnnotationTrail.step_at.
Print Assumptions ArithmeticFusedAnnotationTrail.step.
