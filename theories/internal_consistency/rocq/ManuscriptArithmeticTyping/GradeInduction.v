(** Bounded induction over the actual six-rule proof tree. Every recursive
    invocation below uses a child physical code of the current rule. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallArguments
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticDomainDeductions ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticSuccessorDeductions
 ArithmeticPairDeductions ArithmeticMaximumFunctionality ArithmeticFactTransport.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation sh := shift_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Definition typed V H n D E c t T g := fact H (Succ V) ArithmeticCheckerProgram.Rule [n;D;E;c;t;T;g].
Definition row V H c := ArithmeticBoundedQuantifierBlocks.alls 5 V
 (Imp (typed (up 5 V) (up 5 H) (Var 4) (Var 3) probe_grades (up 5 c) (Var 2) (Var 1) (Var 0))
 (Imp (inert (up 5 V) (up 5 H) (Var 2)) (Eq (Var 0) Zero))).
Definition property V H := row (sh V) (sh H) (Var 0).
Definition prior V H c := ArithmeticInductionSyntax.before (property V H) c.
Lemma row_sub V H c f : subst_formula f (row V H c)=row (subst_term f V) (subst_term f H) (subst_term f c).
Proof.
 unfold row,typed,inert;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma row_ren V H c f : rename_formula f (row V H c)=row (rn f V) (rn f H) (rn f c).
Proof.
 unfold row,typed,inert;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite !fact_rename;
 cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Lemma at_term V H c : inst c (property V H)=row V H c.
Proof. unfold inst,property;rewrite row_sub,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f : rename_formula (lift_rename f) (property V H)=property (rn f V) (rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H c f : rename_formula f (prior V H c)=prior (rn f V) (rn f H) (rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H c : bounded (row V H c).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat apply bounded_imp;first [apply fact_bounded|constructor]. Qed.
Lemma read G V H n D c t T g (A:derives G(row V H c))
 (P:derives G(typed V H n D probe_grades c t T g)) (N:derives G(inert V H t)) : derives G(Eq g Zero).
Proof.
 pose (a:=fun i=>nth i [g;T;t;D;n] Zero).
 assert (B:forall i,i<5->derives G (Le (a i) V)).
 { intros [|[|[|[|[|i]]]]] l;try lia; eapply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 6 P)|exact (field_bound _ _ _ _ _ 5 P)|exact (field_bound _ _ _ _ _ 4 P)|
          exact (field_bound _ _ _ _ _ 1 P)|exact (field_bound _ _ _ _ _ 0 P)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ a B A) as F.
 unfold typed,inert in F;cbn [subst_formula] in F;rewrite !fact_subst in F;
 cbn [map subst_term] in F;rewrite !ArithmeticLocalAssignments.assign_up in F.
 exact (imp_elim _ _ _ (imp_elim _ _ _ F P) N).
Qed.
Lemma child_code G tag xs i (L:i<length xs) : derives G (Le (Succ (nth i xs Zero)) (node tag xs)).
Proof.
 eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 revert i L;induction xs as [|x xs IH];intros [|i] l;try (cbn in l;lia).
 - apply ArithmeticPairDeductions.left_bound.
 - eapply ArithmeticOrderDeductions.transitive;[apply IH;cbn in l;lia|].
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Lemma change_env G V H n D E E' c t T g (same:derives G (Eq E E')) (P:derives G (typed V H n D E c t T g)) :
 derives G (typed V H n D E' c t T g).
Proof.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;t;T;g]);[|exact P].
 repeat split;first [exact same|apply eq_reflexivity|exact tt].
Qed.
Lemma change_head G V H t u (E:derives G(Eq t u)) (N:derives G(inert V H t)):derives G(inert V H u).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [t]); [split;[exact E|exact tt]|exact N]. Qed.
Lemma recurse G V H n D E c t T g parent tag xs i (slot:i<length xs)
 (I:derives G (prior V H parent)) (at_parent:derives G (Eq (node tag xs) parent))
 (at_child:nth i xs Zero=c) (at_env:derives G (Eq E probe_grades))
 (P:derives G (typed V H n D E c t T g)) (N:derives G (inert V H t)) : derives G (Eq g Zero).
Proof.
 pose proof (ArithmeticOrderDeductions.right_equality _ _ _ _ at_parent (child_code G tag xs i slot)) as lt.
 rewrite at_child in lt.
 pose proof (ArithmeticPrefixRules.use_row _ _ _ _ I lt) as A;rewrite at_term in A.
 eapply read;[exact A|eapply change_env;[exact at_env|exact P]|exact N].
Qed.
Local Ltac field F j := let e:=fresh in pose proof (F j) as e;
  cbn [head_row typing snd nth] in e;exact e.
Lemma step G W V R H n D c t T g (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (I:derives G (prior V H c))
 (P:derives G (typed V H n D probe_grades c t T g)) (N:derives G(inert V H t)) :
 derives G (Eq g Zero).
Proof.
 eapply (inspect _ _ _ _ _ types _ _ _ type_group type_family M P).
 intros k K;destruct k;cbn in K;try solve [exfalso;intuition discriminate].
 all:intros J f a mv F C S;cbn [rename_formula rename_term].
 1,3:apply symmetry;field F 6.
 - eapply transitivity;[apply symmetry;field F 6|].
   pose proof (mv _ M) as moved;rewrite TypingViews.model_ren in moved.
   eapply probe_lookup;[exact moved|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [a 2;a 4;a 6]);
     [split;[field F 2|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]|exact (C 1 _ _ eq_refl)].
 - pose proof (mv _ M) as moved;rewrite TypingViews.model_ren in moved.
   eapply no_lambda;[exact moved|].
   pose proof (mv _ N) as neutral;unfold inert in neutral;rewrite fact_rename in neutral.
   eapply change_head;[apply symmetry;field F 4|exact neutral].
 - pose proof (mv _ M) as moved;rewrite TypingViews.model_ren in moved.
   pose proof (mv _ Raw) as raw;rewrite ArithmeticCheckerFacts.model_rename in raw.
   pose proof (mv _ I) as prior0;rewrite prior_ren in prior0.
   pose proof (mv _ N) as neutral;unfold inert in neutral;rewrite fact_rename in neutral.
   assert (callee:derives J (inert (rn f V) (rn f H) (a 7))).
   { eapply operator;[exact moved|]. eapply change_head;[apply symmetry;field F 4|exact neutral]. }
   assert (zero_grade:derives J (Eq (a 13) Zero)).
   { eapply (recurse _ _ _ _ _ _ _ _ _ _ _ _ _ 6);[|exact prior0|field F 3|reflexivity|field F 2|exact (C 0 _ _ eq_refl)|exact callee].
     Unshelve. all:try (cbn;lia). }
   pose proof (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ raw (S 2 _ _ eq_refl)) as max.
   apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticOrderDeductions.right_equality _ _ _ _ zero_grade (and_left _ _ _ max))|apply ArithmeticOrderDeductions.zero].
 - pose proof (mv _ I) as prior0;rewrite prior_ren in prior0.
   pose proof (mv _ N) as neutral;unfold inert in neutral;rewrite fact_rename in neutral.
   eapply transitivity;[apply symmetry;field F 6|].
   eapply (recurse _ _ _ _ _ _ _ _ _ _ _ _ _ 2);
    [|exact prior0|field F 3|reflexivity|field F 2|exact (C 0 _ _ eq_refl)|].
   + cbn;lia.
   + eapply change_head;[apply symmetry;field F 4|exact neutral].
Qed.
Lemma advance G W V R H c (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (I:derives G(prior V H c)) : derives G(row V H c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V _ _ M) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite TypingViews.model_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V _ _ Raw) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V _ _ I) as d;unfold ArithmeticQuantifierBlocks.raise in d;rewrite prior_ren in d.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply step;[do 2 apply under;exact m|do 2 apply under;exact r|do 2 apply under;exact d|apply under,here|apply here].
Qed.
Theorem all_proofs G W V R H (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W))) : derives G (All (property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite TypingViews.model_ren in m.
 pose proof (renaming _ _ Datatypes.S Raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
 apply all_intro,imp_intro; eapply advance;[apply under;exact m|apply under;exact r|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem neutral_grade G W V R H n D c t T g (M:derives G (TypingProgram.model V R (Succ W) H))
 (Raw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (P:derives G (typed V H n D probe_grades c t T g)) (N:derives G(inert V H t)) : derives G(Eq g Zero).
Proof.
 pose proof (all_elim _ _ c (all_proofs _ _ _ _ _ M Raw)) as A;rewrite at_term in A;eapply read;eassumption.
Qed.
Print Assumptions all_proofs.
Print Assumptions neutral_grade.
