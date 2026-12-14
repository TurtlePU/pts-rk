(** All free declarations shared by the body and the supplied operand.
    The original substitution and its two selector observers occupy fixed
    parameters. Each queried occurrence remembers its offset from the root. *)
From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseAssignments
 ArithmeticSelectedStampProgram ArithmeticCheckerFacts ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers
 ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepActions ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedLexical ArithmeticLiftedPassInvariant ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOrigins.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pos:=ArithmeticFusedSelectedLexical.position.
Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation tail:=ArithmeticFusedSelectedLexical.tail.
Definition named (p:fs) i g k:=if Nat.eq_dec k 16 then i else if Nat.eq_dec k 17 then g else p k.
Definition inputs (p:fs) i g:=And (Le (p 19)i)(And (Le i(p 15))(And (Le g(p 18))
 (And (sel (p 25)(p 26)(p 15)i(p 21)(p 22)g)(sel (p 27)(p 28)(p 20)(Succ i)(p 23)(p 24)g)))).
Definition test (p:fs) n t l i g:=Imp (inputs p i g)(pos (named p i g)n t l).
Lemma inputs_ren p i g f:rename_formula f (inputs p i g)=inputs (ren f p)(rn f i)(rn f g).
Proof. unfold inputs;cbn [rename_formula];rewrite !ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma test_ext p q n t l i g (E:forall x,p x=q x):test p n t l i g=test q n t l i g.
Proof.
 unfold test,inputs;repeat rewrite E;f_equal;apply ArithmeticFusedSelectedLexical.position_ext;intro k;unfold named.
 destruct (Nat.eq_dec k 16), (Nat.eq_dec k 17);first [reflexivity|apply E].
Qed.
Lemma test_ren p n t l i g f:rename_formula f (test p n t l i g)=test (ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f g).
Proof. unfold test;cbn [rename_formula];rewrite inputs_ren,ArithmeticFusedSelectedLexical.position_ren;f_equal;apply ArithmeticFusedSelectedLexical.position_ext;intro k;unfold ren,named;destruct (Nat.eq_dec k 16),(Nat.eq_dec k 17);reflexivity. Qed.
Lemma test_sub p n t l i g f:subst_formula f (test p n t l i g)=test (sub f p)(st f n)(st f t)(st f l)(st f i)(st f g).
Proof. unfold test,inputs;cbn [subst_formula];rewrite !ArithmeticSelectedStampProgram.selected_subst,ArithmeticFusedSelectedLexical.position_sub;f_equal;apply ArithmeticFusedSelectedLexical.position_ext;intro k;unfold sub,named;destruct (Nat.eq_dec k 16),(Nat.eq_dec k 17);reflexivity. Qed.
Definition all (p:fs) n t l:=alls 2 (rank p)(test (ren (fun i=>2+i)p)(up 2 n)(up 2 t)(up 2 l)(Var 1)(Var 0)).
Lemma all_ext p q n t l (E:forall i,p i=q i):all p n t l=all q n t l.
Proof. unfold all;assert (r:rank p=rank q) by (unfold rank;repeat rewrite E;reflexivity);rewrite r;f_equal;apply test_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma all_ren p n t l f:rename_formula f (all p n t l)=all (ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold all;rewrite all_block_rename,test_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply test_ext;intro i;apply up_rename. Qed.
Lemma all_sub p n t l f:subst_formula f (all p n t l)=all (sub f p)(st f n)(st f t)(st f l).
Proof. unfold all;rewrite block_subst,test_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply test_ext;intro i;apply lifted_up. Qed.
Definition use G p n t l i g (S:derives G (all p n t l))(I:derives G (Le i(rank p)))(V:derives G (Le g(rank p)))(P:derives G (inputs p i g)):
 derives G (pos (named p i g)n t l).
Proof.
 pose (a:=fun j=>nth j [g;i] Zero).
 assert (B:forall j,j<2->derives G (Le (a j)(rank p))) by (intros [|[|j]] H;first [exact I|exact V|lia]).
 pose proof (assigned 2 G (rank p) _ a B S) as v.
 rewrite test_sub,!assign_up,(test_ext _ p _ _ _ _ _ (fun j=>assign_up 2 a (p j))) in v;eapply imp_elim;[exact v|exact P].
Defined.
Definition introduce G p n t l
 (each:forall J f i g,mv G J f->derives J (Le i(rank(ren f p)))->derives J (Le g(rank(ren f p)))->
  derives J (inputs (ren f p)i g)->derives J (pos (named (ren f p)i g)(rn f n)(rn f t)(rn f l))):
 derives G (all p n t l).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set (f:=fun i=>2+i).
 eapply (each _ f (Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| | |apply here].
 all:rewrite <-ArithmeticUniformStampObservers.rank_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia.
Defined.
Definition permit (p:fs):=And (Le (p 23)(rank(tail p))) (Le (p 26)(rank(tail p))).
Definition action (p:fs) d n t l (g h:term):=And (Imp (Eq d Zero)(all p n t l))(Imp (Eq d two)(permit p)).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(unfold action,permit;apply bounded_and;apply bounded_imp;first [apply bounded_eq|apply bounded_and;apply bounded_le|apply alls_bounded;unfold test,inputs;apply bounded_imp;[repeat first [apply ArithmeticCheckerFacts.fact_bounded|apply bounded_le|apply bounded_and]|apply exists_bounded;apply bounded_and;[apply bounded_eq|apply ArithmeticCheckerFacts.fact_bounded]]]))
 (fun p q d n t l g h E=>ltac:(unfold action,permit;rewrite (all_ext _ q _ _ _ E),(E 23),(E 26);unfold tail,rank;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,permit;cbn [rename_formula];rewrite all_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,permit;cbn [subst_formula];rewrite all_sub,ArithmeticUniformSweepActions.rank_sub;reflexivity)).
Definition origin_in G p n t l g h (H:derives G (all p n t l)):derives G (ArithmeticUniformSweepWitness.origin motive p n t l g h).
Proof. apply and_intro;[apply imp_intro,under;exact H|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply here]. Defined.
Definition origin_out G p n t l g h (H:derives G (ArithmeticUniformSweepWitness.origin motive p n t l g h)):derives G (all p n t l).
Proof. eapply imp_elim;[eapply and_left;exact H|apply eq_reflexivity]. Defined.
Definition enabled G p q (N:derives G (Le(p 15)(rank p)))(B:derives G (Le(p 18)(rank p))):derives G (ArithmeticUniformSweepSite.allowed motive p q).
Proof. apply and_intro;apply imp_intro;[eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here|apply under,and_intro;assumption]. Defined.
Definition bounds G p q i g (A:derives G (ArithmeticUniformSweepSite.allowed motive p q))(H:derives G (inputs p i g)):
 derives G (And (Le i(rank p))(Le g(rank p))).
Proof.
 pose (P:=imp_elim _ _ _ (and_right _ _ _ A)(eq_reflexivity G two)).
 apply and_intro;eapply transitive;[eapply and_left;eapply and_right;exact H|eapply and_left;exact P|eapply and_left;do 2 eapply and_right;exact H|eapply and_right;exact P].
Defined.
Definition edge G p n t l g h u a b:derives G (ArithmeticUniformSweepWitness.edge motive p n t l g h u a b).
Proof. apply and_intro;apply imp_intro;[eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here|apply ArithmeticLiftedPassInvariant.next_impossible,here]. Defined.
End ArithmeticFusedSelectedOrigins.
Print Assumptions ArithmeticFusedSelectedOrigins.introduce.
