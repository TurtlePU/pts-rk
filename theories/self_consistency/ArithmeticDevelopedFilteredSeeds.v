(** A source query can be replaced by another when every discarded
    seed is a literal lambda or a zero-budget occurrence. The finite
    union with those sources satisfies the original closure laws. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticLiftedPassStorage
 ArithmeticDevelopedQueryFilter ArithmeticDevelopedFilteredEdges ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFilteredSeeds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included.
Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation book:=ArithmeticDevelopedQueryFilter.book. Local Abbreviation fs:=(nat->term).
Definition selected Q P p V R i j (s:fs):=Imp(key(canon Q)true p(s 0)(s 1)(s 2)i j)(Or(inc V R(s 0)(s 1)(s 2))(key(canon P)true p(s 0)(s 1)(s 2)i j)).
Definition covers Q P p V R i j:=alls 3(rank p)(selected Q P(ren(fun k=>3+k)p)(up 3 V)(up 3 R)(up 3 i)(up 3 j)Var).
Lemma selected_ext Q P p q V R i j s v(E:forall k,p k=q k)(H:forall k,k<3->s k=v k):selected Q P p V R i j s=selected Q P q V R i j v.
Proof. unfold selected,key;repeat rewrite H by lia;rewrite(ArithmeticRankedOccurrenceInduction.test_ext(canon Q)p q _ _ _ _ _ _ E),(ArithmeticRankedOccurrenceInduction.test_ext(canon P)p q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma selected_ren Q P p V R i j s f:rename_formula f(selected Q P p V R i j s)=selected Q P(ren f p)(rn f V)(rn f R)(rn f i)(rn f j)(ren f s).
Proof. unfold selected,key;cbn [rename_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticDevelopedNormalClass.inc_ren;reflexivity. Qed.
Lemma selected_sub Q P p V R i j s f:subst_formula f(selected Q P p V R i j s)=selected Q P(sub f p)(st f V)(st f R)(st f i)(st f j)(sub f s).
Proof. unfold selected,key;cbn [subst_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticDevelopedNormalClass.inc_sub;reflexivity. Qed.
Lemma covers_ren Q P p V R i j f:rename_formula f(covers Q P p V R i j)=covers Q P(ren f p)(rn f V)(rn f R)(rn f i)(rn f j).
Proof. unfold covers;rewrite all_block_rename,selected_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply selected_ext;[intro k;apply up_rename|intros k h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Definition at_seed G Q P p V R i j s(b:forall k,k<3->derives G(Le(s k)(rank p)))(C:derives G(covers Q P p V R i j)):derives G(selected Q P p V R i j s).
Proof. pose proof(assigned 3 G(rank p)_ s b C)as H;rewrite selected_sub,!assign_up,(selected_ext Q P _ p _ _ _ _ _ s)in H;[exact H|intro k;apply assign_up|intros k b0;apply assign_before;exact b0]. Defined.
Theorem close G Q P p q R Z Y U T old large i j (B:bank G p R Z Y U T)(M:derives G(ArithmeticUniformStampObservers.models p))(pass:derives G(ArithmeticLiftedPassStorage.ready p q))
 (tab:derives G(book(rank p)(cap p)Z old large))(base:derives G(laws P p old i j))(source:derives G(covers Q P p(cap p)Z i j)):derives G(laws Q p large i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>7+k).
 pose(m:=fun X (v:derives G X)=>ArithmeticBoundedQuantifierBlocks.push 7(rank p)G X v).
 assert(mv:ArithmeticSourceModelWitnesses.extends G(context 7(rank p)G) f)by exact m.
 assert(room:forall h,h<7->derives (context 7(rank p)G)(Le(Var h)(rank(ren f p))))by(intros h b;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply ArithmeticClauseAssignments.variable_bound;exact b).
 pose proof(mv _ source)as c;rewrite covers_ren,ArithmeticDevelopedNormalSupply.carrier_ren in c.
 eapply(ArithmeticDevelopedFilteredEdges.node _ Q P(ren f p)(ren f q)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f old)(rn f large)(rn f i)(rn f j)Var
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv B)).
 - pose proof(mv _ M)as a;rewrite ArithmeticUniformStampObservers.models_ren in a;exact a.
 - pose proof(mv _ pass)as a;rewrite ArithmeticLiftedPassStorage.ready_ren in a;exact a.
 - pose proof(mv _ tab)as a;rewrite ArithmeticDevelopedQueryFilter.book_ren,ArithmeticUniformStampObservers.rank_ren,ArithmeticDevelopedNormalSupply.carrier_ren in a;exact a.
 - exact room.
 - pose proof(mv _ base)as a;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_ren in a;exact a.
 - apply at_seed;[intros h z;apply room;lia|exact c].
Qed.
End ArithmeticDevelopedFilteredSeeds.
Print Assumptions ArithmeticDevelopedFilteredSeeds.close.
