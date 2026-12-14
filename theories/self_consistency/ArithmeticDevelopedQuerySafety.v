(** A finite invariant for one pair of grades may be reused at every
    physical sweep. A member which is observed to be a lambda must have
    that pair on its actual stamp. All quantifiers range over the
    existing finite occurrence and rank carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedDigits ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticUniformSweepActions ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedQuerySafety.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation id0:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws. Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation asked:=ArithmeticFusedOccurrenceCopyRoot.requested.
Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyTreeLive.cap. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition point p Z i j (s:nat->term):=Imp(mem Z(id0(s 0)(s 1)(s 2)))(asked true(pars p)(s 0)(s 1)(s 2)i j).
Definition accepts p Z i j:=alls 3(rank p)(point(ren(fun k=>3+k)p)(up 3 Z)(up 3 i)(up 3 j)Var).
Definition checked Q p Z i j:=And(laws Q p Z i j)(accepts p Z i j).
Definition certificate Q p i j:=exists_block 1(cap p)(checked Q(ren(fun k=>1+k)p)(Var 0)(up 1 i)(up 1 j)).
Lemma point_ext p q Z i j s v(E:forall h,p h=q h)(H:forall h,h<3->s h=v h):point p Z i j s=point q Z i j v.
Proof. unfold point;repeat rewrite H by lia;rewrite(ArithmeticFusedOccurrenceCopyRequests.asked_ext true p q _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren p Z i j s f:rename_formula f(point p Z i j s)=point(ren f p)(rn f Z)(rn f i)(rn f j)(ren f s).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyRequests.asked_ren,ArithmeticFiniteSetActions.member_rename,ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Lemma point_sub p Z i j s f:subst_formula f(point p Z i j s)=point(sub f p)(st f Z)(st f i)(st f j)(sub f s).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyRequests.asked_sub,ArithmeticFiniteSetActions.member_subst,ArithmeticFusedOccurrenceCopyTree.key_sub;reflexivity. Qed.
Lemma accepts_ext p q Z i j(E:forall h,p h=q h):accepts p Z i j=accepts q Z i j.
Proof. unfold accepts;assert (v:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite v;f_equal;apply point_ext;[intro h;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma accepts_ren p Z i j f:rename_formula f(accepts p Z i j)=accepts(ren f p)(rn f Z)(rn f i)(rn f j).
Proof. unfold accepts;rewrite all_block_rename,point_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply point_ext;[intro h;apply up_rename|intros h B;unfold ren;cbn;destruct h as [|[|[|h]]];try reflexivity;lia]. Qed.
Lemma accepts_sub p Z i j f:subst_formula f(accepts p Z i j)=accepts(sub f p)(st f Z)(st f i)(st f j).
Proof. unfold accepts;rewrite block_subst,point_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply point_ext;[intro h;apply lifted_up|intros h B;apply lifts_before;exact B]. Qed.
Lemma checked_ext Q p q Z i j(E:forall h,p h=q h):checked Q p Z i j=checked Q q Z i j.
Proof. unfold checked;rewrite(accepts_ext p q _ _ _ E),(ArithmeticFusedOccurrenceCopyQuerySpan.laws_ext Q p q _ _ _ E);reflexivity. Qed.
Lemma checked_ren Q p Z i j f:rename_formula f(checked Q p Z i j)=checked Q(ren f p)(rn f Z)(rn f i)(rn f j).
Proof. unfold checked;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_ren,accepts_ren;reflexivity. Qed.
Lemma checked_sub Q p Z i j f:subst_formula f(checked Q p Z i j)=checked Q(sub f p)(st f Z)(st f i)(st f j).
Proof. unfold checked;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_sub,accepts_sub;reflexivity. Qed.
Lemma certificate_ren Q p i j f:rename_formula f(certificate Q p i j)=certificate Q(ren f p)(rn f i)(rn f j).
Proof. unfold certificate;rewrite block_rename,checked_ren,!up_rename,ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;f_equal;apply checked_ext;intro h;apply up_rename. Qed.
Definition pack G Q p Z i j(B:derives G(Le Z(cap p)))(C:derives G(checked Q p Z i j)):derives G(certificate Q p i j).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 1(cap p)_ (fun _=>Z));[intros;exact B|].
 rewrite checked_sub,!assign_up,(checked_ext Q _ p _ _ _ (fun h=>assign_up 1 (fun _=>Z)(p h)));exact C. Defined.
Definition use_set G p Z i j n t l(B:derives G(Le n(rank p)))(C:derives G(Le t(rank p)))(D:derives G(Le l(rank p)))
 (A:derives G(accepts p Z i j))(M:derives G(mem Z(id0 n t l))):derives G(asked true(pars p)n t l i j).
Proof. pose(s:=fun h=>nth h [n;t;l]Zero). pose proof(assigned 3 G(rank p)_ s ltac:(intros [|[|[|h]]] h0;first[exact B|exact C|exact D|lia])A)as rule.
 rewrite point_sub,!assign_up,(point_ext _ p _ _ _ _ s)in rule;[exact(imp_elim _ _ _ rule M)|intro h;apply assign_up|intros h b;apply assign_before;exact b]. Defined.
Theorem read G Q p i j n t l(B:derives G(Le n(rank p)))(C:derives G(Le t(rank p)))(D:derives G(Le l(rank p)))
 (A:derives G(certificate Q p i j))(R:derives G(span Q p n t l i j)):derives G(asked true(pars p)n t l i j).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact A];unfold raise;set(f:=fun k=>1+k).
 match goal with |-derives (?A0::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(cap p)A0);pose(H:=here (context 1 (cap p) G) A0)end.
 rewrite ArithmeticFusedOccurrenceCopyRequests.asked_ren;pose proof(m _ R)as old;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren in old.
 assert(bound:derives _ (Le(Var 0)(cap(ren f p)))) by (rewrite <-ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia).
 eapply(use_set _ (ren f p)(Var 0));[rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ B)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ C)|rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ D)|exact(and_right _ _ _ H)|].
 exact(ArithmeticFusedOccurrenceCopyQuerySpan.specialize _ Q(ren f p)_ _ _ _ _ (Var 0)bound old(and_left _ _ _ H)).
Qed.
End ArithmeticDevelopedQuerySafety.
Print Assumptions ArithmeticDevelopedQuerySafety.read.
