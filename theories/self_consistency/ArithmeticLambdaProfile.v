(** The domain and body grades of a literal lambda as a bounded EA formula.
    Its witnesses are fields of the two actual child rank rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedGradeFunctionality ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticRankedUniformObserver ArithmeticUniformSweepActions ArithmeticUniformLambdaView ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLambdaProfile.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Definition data (p:fs) d n t l g dom res A b al bl h:=And (Eq t (lam A b))(And (Eq l (bind g dom al bl))(mark (p 4)(rank p) d (Succ n) b bl res h)).
Definition has (p:fs) d n t l g dom res:=exists_block 5 (rank p)(data (ren (fun i=>5+i) p)(up 5 d)(up 5 n)(up 5 t)(up 5 l)(up 5 g)(up 5 dom)(up 5 res)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma data_ext p q d n t l g i j A b al bl h (H:forall v,p v=q v):data p d n t l g i j A b al bl h=data q d n t l g i j A b al bl h.
Proof. unfold data,rank,ArithmeticRankedUniformObserver.size;repeat rewrite H;reflexivity. Qed.
Lemma data_ren p d n t l g i j A b al bl h f:rename_formula f (data p d n t l g i j A b al bl h)=data (ren f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f i)(rn f j)(rn f A)(rn f b)(rn f al)(rn f bl)(rn f h).
Proof. unfold data,bind;cbn [rename_formula];rewrite binary_rename,!ArithmeticCallSyntax.pair_rename,ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma data_sub p d n t l g i j A b al bl h f:subst_formula f (data p d n t l g i j A b al bl h)=data (sub f p)(st f d)(st f n)(st f t)(st f l)(st f g)(st f i)(st f j)(st f A)(st f b)(st f al)(st f bl)(st f h).
Proof. unfold data,bind;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst,ArithmeticRankedRedexProgram.fact_subst,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma has_ren p d n t l g i j f:rename_formula f (has p d n t l g i j)=has (ren f p)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f i)(rn f j).
Proof. unfold has;rewrite ArithmeticBoundedClauseSyntax.block_rename,data_ren,!ArithmeticBoundedClauseSyntax.up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply data_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma has_sub p d n t l g i j f:subst_formula f (has p d n t l g i j)=has (sub f p)(st f d)(st f n)(st f t)(st f l)(st f g)(st f i)(st f j).
Proof. unfold has;rewrite ArithmeticGroundHornSyntax.block_subst,data_sub,!ArithmeticGroundHornSyntax.lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply data_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma has_bounded p d n t l g i j:bounded (has p d n t l g i j).
Proof. apply exists_bounded;apply bounded_and;[constructor|apply bounded_and;[constructor|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Definition pack G p d n t l g i j A b al bl av bv dom h z (V:derives G (view p d n A b l g al bl av bv dom h z))
 (E:derives G (Eq t (lam A b)))(I:derives G (Eq dom i))(J:derives G (Eq bv j)):derives G (has p d n t l g i j).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ V))) as ad;pose proof (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V)))) as bod.
 pose (s:=fun i=>nth i [z;bl;al;b;A] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 5 (rank p) _ s).
 - intros [|[|[|[|[|v]]]]] less;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(rank p)) Context [d;Succ n;b;bl;bv;z] 5 bod)|
 exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(rank p)) Context [d;Succ n;b;bl;bv;z] 3 bod)|exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(rank p)) Context [d;n;A;al;av;h] 3 ad)|
 exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(rank p)) Context [d;Succ n;b;bl;bv;z] 2 bod)|exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(rank p)) Context [d;n;A;al;av;h] 2 ad)].
 - rewrite data_sub,!assign_up,(data_ext _ p _ _ _ _ _ _ _ _ _ _ _ _ (fun i=>assign_up 5 s (p i))).
   apply and_intro;[exact E|apply and_intro].
   + eapply transitivity;[eapply and_left;exact V|apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact I]|apply eq_reflexivity]].
   + eapply ArithmeticFactTransport.transport;[|exact bod];repeat first [split|exact tt|apply eq_reflexivity|exact J].
Qed.
Definition compare G p q d n m e A b l s g v al bl ag bg dom ah bh u z x y i h j
 (P:derives G (models p))(Q:derives G (models q))(I:derives G (view p d n A b l g al bl ag bg dom ah bh))
 (H:derives G (view q e m A b s v u z x y i h j))(E:derives G (Eq l s)):derives G (And (Eq dom i)(Eq bg y)).
Proof.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ I)) (transitivity _ _ _ _ E (and_left _ _ _ H))) as eq.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ eq)) as lab.
 apply and_intro;[exact (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ eq))|].
 eapply (ArithmeticRankedGradeFunctionality.unique G (pars p)(pars q) d (Succ n) e (Succ m) b z bg bh y j);
 [eapply and_left;eapply and_right;exact P|eapply and_left;eapply and_right;exact Q| |eapply and_left;eapply and_left;do 2 eapply and_right;exact H].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_left;do 2 eapply and_right;exact I];repeat first [split|exact tt|apply eq_reflexivity|exact lab].
Qed.
End ArithmeticLambdaProfile.
Print Assumptions ArithmeticLambdaProfile.pack.
Print Assumptions ArithmeticLambdaProfile.compare.
