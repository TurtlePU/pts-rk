(** One constructor interface for all counted worker clauses. It retains the
    original source head separately from recursive counts and environment
    facts; every assignment and constructed head has an explicit bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticSuccessorDeductions ArithmeticHornProofs
 ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryProgram
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.
Module ArithmeticWorkerWorkConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts.

Lemma query_rename op xs w f : rename_term f (query op xs w)=
 query op (map (rename_term f) xs) (rename_term f w).
Proof. unfold query;rewrite invoke_rename,map_app;reflexivity. Qed.
Lemma query_subst op xs w f : subst_term f (query op xs w)=
 query op (map (subst_term f) xs) (subst_term f w).
Proof. unfold query;rewrite invoke_subst,map_app;reflexivity. Qed.
Lemma source_subst op xs f : subst_term f (source op xs)=source op (map (subst_term f) xs).
Proof. unfold source,ArithmeticHereditaryProgram.query;apply invoke_subst. Qed.
Lemma make_recursive op xs w rec ext : recursive (make op xs w rec ext)=rec.
Proof. unfold make,ArithmeticHereditaryProgram.make_rule,recursive;cbn.
 rewrite firstn_app,firstn_all,Nat.sub_diag;cbn;apply app_nil_r. Qed.
Lemma make_external op xs w rec ext : external (make op xs w rec ext)=source op xs::ext.
Proof. unfold make,ArithmeticHereditaryProgram.make_rule,external;cbn.
 rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity. Qed.

Definition realize G U R m T op xs w rec ext k a
 (EK:nth_error program k=Some (make op xs w rec ext))
 (HM:derives G (model U R m T (Succ U)))
 (HB:forall i,i<local_count (body (make op xs w rec ext))->derives G (Le (a i) U))
 (HF:derives G (ArithmeticHereditaryFacts.fact R m (original op)
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)))
 (HR:derives G (values (predicate T (Succ U))
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) rec)))
 (HE:derives G (values (predicate R m)
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) ext)))
 (HC:derives G (Le (query op
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)
   (subst_term (assign (local_count (body (make op xs w rec ext))) a) w)) U)) :
 derives G (fact T (Succ U) op
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)
   (subst_term (assign (local_count (body (make op xs w rec ext))) a) w)).
Proof.
 eapply ArithmeticRelativeHornConstruction.instance;[exact EK|exact HM|exact HB| | | | |apply successor_monotone;exact HC].
 - change (derives G (Eq
     (subst_term (assign (local_count (body (make op xs w rec ext))) a) (query op xs w))
     (query op (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)
       (subst_term (assign (local_count (body (make op xs w rec ext))) a) w))));
   rewrite query_subst;apply eq_reflexivity.
 - apply eq_reflexivity.
 - rewrite make_recursive;exact HR.
 - rewrite make_external;cbn [map values];rewrite source_subst.
   apply and_intro;[rewrite predicate_inst;exact HF|exact HE].
Defined.
End ArithmeticWorkerWorkConstruction.
