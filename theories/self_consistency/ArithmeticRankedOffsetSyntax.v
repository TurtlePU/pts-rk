(** One fixed offset of arbitrary size, with an independently observed
    well-scoped destination at any depth. Only three fields vary per node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankStampShiftSyntax ArithmeticRankedOccurrenceInduction ArithmeticOffsetShiftProgram.
Module ArithmeticRankedOffsetSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition work (p:fs) j:=match j with 2=>p 6|3=>p 7|6=>p 2|7=>p 3|_=>p j end.
Definition setup G p:= (ArithmeticRankStampShiftSyntax.setup G (work p) *
 derives G (ArithmeticOffsetShiftProgram.model (p 8) (p 10) (Succ (p 8)) (p 9) (Succ (p 8))))%type.
Definition moved (p:fs) j t u:=ArithmeticOffsetShiftProgram.fact (p 9) (Succ (p 8)) j (p 11) t u.
Definition scoped (p:fs) m u:=raw (p 6) (Succ (p 7)) Scope [m;u].
Definition bound (p:fs):=Add (p 7) (p 8).
Definition req (p:fs) d t l g h j m u:=Imp (moved p j t u) (Imp (scoped p m u) (mark (p 5) (p 4) d m u l g h)).
Definition action (p:fs) d (n:term) t l g h:=alls 3 (bound p) (req (ren (fun i=>3+i) p) (up 3 d) (up 3 t) (up 3 l) (up 3 g) (up 3 h) (Var 2) (Var 1) (Var 0)).
Lemma req_ext p q d t l g h j m u (E:forall i,p i=q i):req p d t l g h j m u=req q d t l g h j m u.
Proof. unfold req,moved,scoped;repeat rewrite E;reflexivity. Qed.
Lemma req_rename p d t l g h j m u f:rename_formula f (req p d t l g h j m u)=req (ren f p) (rename_term f d) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h) (rename_term f j) (rename_term f m) (rename_term f u).
Proof. unfold req,moved,scoped;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma req_subst p d t l g h j m u f:subst_formula f (req p d t l g h j m u)=req (sub f p) (subst_term f d) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h) (subst_term f j) (subst_term f m) (subst_term f u).
Proof. unfold req,moved,scoped,ArithmeticOffsetShiftProgram.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity. Qed.
Lemma action_ext p q d n t l g h (E:forall i,p i=q i):action p d n t l g h=action q d n t l g h.
Proof. unfold action,bound;rewrite (E 7),(E 8);f_equal;apply req_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma action_rename p d n t l g h f:rename_formula f (action p d n t l g h)=action (ren f p) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h).
Proof. unfold action;rewrite all_block_rename,req_rename,!up_rename;f_equal;apply req_ext;intro i;apply up_rename. Qed.
Lemma action_subst p d n t l g h f:subst_formula f (action p d n t l g h)=action (sub f p) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,req_subst,!lifted_up;f_equal;apply req_ext;intro i;apply lifted_up. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold req,moved,scoped,ArithmeticOffsetShiftProgram.fact;repeat first [apply bounded_imp|apply ArithmeticCheckerFacts.fact_bounded])) action_ext action_rename action_subst.
Definition use G p d n t l g h j m u (A:derives G (action p d n t l g h)) (H:derives G (moved p j t u)) (C:derives G (scoped p m u)):derives G (mark (p 5) (p 4) d m u l g h).
Proof.
 pose (s:=fun i=>nth i [u;m;j] Zero).
 assert (sc:forall i,derives G (Le (nth i [m;u] Zero) (bound p))) by (intros i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 7)) Scope [m;u] i C)|apply ArithmeticAdditionCancellation.extend_right]).
 assert (bj:derives G (Le j (bound p))) by (eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 8)) Shift [j;p 11;t;u] 0 H)|apply ArithmeticDigitBounds.extend_left]).
 assert (B:forall i,i<3->derives G (Le (s i) (bound p))) by (intros [|[|[|i]]] z;try lia;first [exact (sc 1)|exact (sc 0)|exact bj]).
 pose proof (assigned 3 G _ _ s B A) as r;rewrite req_subst,!assign_up,(req_ext _ p _ _ _ _ _ _ _ _ (fun i=>assign_up 3 s (p i))) in r;exact (imp_elim _ _ _ (imp_elim _ _ _ r H) C).
Defined.
Definition introduce G p d n t l g h (go:forall K f,ext G K f->forall j m u,derives K (moved (ren f p) j (rename_term f t) u)->derives K (scoped (ren f p) m u)->derives K (mark (ren f p 5) (ren f p 4) (rename_term f d) m u (rename_term f l) (rename_term f g) (rename_term f h))):derives G (action p d n t l g h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;eapply (go _ (fun i=>3+i) _ (Var 2) (Var 1) (Var 0));[apply under,here|apply here]. Unshelve. intros X x;do 2 apply under;apply push;exact x. Defined.
End ArithmeticRankedOffsetSyntax.
Print Assumptions ArithmeticRankedOffsetSyntax.use.
