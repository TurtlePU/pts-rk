(** The contraction branch of a bottom-up greedy sweep.  The previous
    function head and its recursively computed head account for the two
    possible ways of paying for this contraction.  The two actual product
    histories align the input and output grades before raw substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSupply ArithmeticRankedSubstitutionBudget ArithmeticGreedyBetaInterfaces ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSweepBeta.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition prices G old s d h
 (tests:derives G (constraints (Application old) s))
 (previous:derives G (Le (s 0) (Succ d)))
 (child:derives G (bounds (Succ d) (s 6) (first_flag (Application old) s) h))
 (exposed:derives G (Eq h one)):
 derives G (And (Le (s 7) d) (Le (s 10) (Succ d))).
Proof.
 assert (paid:derives G (Le (s 6) (Succ d))).
 { eapply or_elim;[exact (imp_elim _ _ _ (and_right _ _ _ child) exposed)| |apply here].
   destruct old.
   - apply under;eapply transitive;[eapply and_left;do 2 eapply and_right;exact tests|exact previous].
   - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry,here]. }
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;eapply transitive;[eapply and_left;exact tests|exact paid]|eapply transitive;[eapply and_left;eapply and_right;exact tests|exact paid]].
Defined.
(** The actual pass exposes a lambda in depth p35.  Its body and argument
    are the two recursively produced stamps at cap d. *)
Definition worker (p s:fs) d i:=match i with
 |9|27|28=>d|10=>s 7|32=>s 10|26=>p 35|29=>Succ(p 35)|34=>Zero|_=>p i end.
Record inputs G (p s:fs) P d domain result:=Inputs {
 family:derives G (ArithmeticOffsetSubstitutionSetup.conditions P);
 room:derives G (Le (p 0) (ArithmeticOffsetSubstitutionSetup.source_bound P));
 scope_argument:derives G (check (ArithmeticOffsetSubstitutionSetup.source_table P) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [p 35;p 17]);
 arg_model:derives G (model_at (ArithmeticRankedSubstitutionSupply.arg p));
 argument:derives G (entry (ArithmeticRankedSubstitutionSupply.arg p) d (p 35) (p 17) (p 11) (s 7) (p 12));
 body_model:derives G (model_at p);
 body:derives G (entry p d (Succ(p 35)) (p 30) (p 31) result (p 33));
 select_model:derives G (ArithmeticSelectedStampProgram.model (p 18) (p 21) (Succ(p 20)) (p 19));
 select_original:derives G (raw (p 20) (p 21) (Succ(p 20)));
 selected:derives G (ArithmeticSelectedStampProgram.selected (p 19) (p 18) (Succ(p 35)) Zero (p 30) (p 31) domain);
 raw_model:derives G (raw (p 13) (p 14) (Succ(p 13)));
 operation:derives G (replaced p Zero (p 17) (p 30) (p 36));
 scope_model:derives G (raw (p 7) (p 6) (Succ(p 7)));
 destination:derives G (scoped p (p 35) (p 36))}.
Definition lower G p s P d domain result (F:inputs G p s P d domain result)
 (paid:derives G (Le (s 7) d)) (align:derives G (And (Eq (s 7) domain) (Eq (s 10) result))):
 ArithmeticRankedSubstitutionSupply.source G (worker p s d) P.
Proof.
 destruct F as [c b sc mr ar mb br ms orl sel mo op mu dest];constructor;
 [exact c|exact b|exact sc|exact mr|exact ar|apply reflexive|apply imp_intro,under;exact paid|exact mb| |apply reflexive|exact ms|exact orl| |exact mo|exact op|exact mu|exact dest].
 - eapply ArithmeticFactTransport.transport;[|exact br];repeat split;first [apply eq_reflexivity|apply symmetry;eapply and_right;exact align|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact sel];repeat split;first [apply eq_reflexivity|apply symmetry;eapply and_left;exact align|exact tt].
Defined.
Theorem contract G old p s P d h env lp rp A B C D y z i j I J a b a' b' domain result X
 (F:inputs G p s P d domain result)
 (tests:derives G (constraints (Application old) s)) (previous:derives G (Le (s 0) (Succ d)))
 (child:derives G (bounds (Succ d) (s 6) (first_flag (Application old) s) h)) (exposed:derives G (Eq h one))
 (caller:ArithmeticGreedyBetaInterfaces.interface G lp (p 35) env A B y i I a b (s 7) (s 10))
 (callee:ArithmeticGreedyBetaInterfaces.interface G rp (p 35) env C D z j J a' b' domain result)
 (join:derives G (Eq y z))
 (use:forall K f Z,let q:=ren f (worker p s d) in ext G K f->
   derives K (ArithmeticRankedSubstitutionBudget.graph q (q 22) Z)->
   derives K (ArithmeticRankedSubstitutionSupply.post q Z)->
   derives K (Le (rename_term f (s 10)) (Succ (rename_term f d)))->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (prices G old s d h tests previous child exposed) as pr.
 pose proof (ArithmeticGreedyBetaInterfaces.matches G lp rp (p 35) env A B C D y z i j I J a b a' b' (s 7) (s 10) domain result caller callee join) as align.
 eapply (ArithmeticRankedSubstitutionSupply.fresh G (worker p s d) P X).
 - apply (lower G p s P d domain result F (and_left _ _ _ pr));do 2 eapply and_right;exact align.
 - intros K f Z m model stamp;eapply (use K f Z m model stamp);exact (m _ (and_right _ _ _ pr)).
Qed.
End ArithmeticRankedSweepBeta.
Print Assumptions ArithmeticRankedSweepBeta.contract.
