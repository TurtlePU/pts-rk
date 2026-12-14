(** A ranked occurrence has an original scope row in a single checker
    sized from its rank carrier. The leaf scope comes from the genuine
    rank derivation and both nonleaf annotations are reconstructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticScopeCarrier ArithmeticScopeConstructors ArithmeticModelCarrier
 ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRankScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation model0:=ArithmeticCheckerFacts.model. Local Abbreviation lim:=ArithmeticScopeCarrier.scope_limit.
Definition table p W R i:=match i with 0|1|2|3=>pars p i|4=>W|_=>R end.
Definition scope(e:fs)(_ n t l g h:term):=raw(e 5)(Succ(e 4))Scope[n;t].
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive scope
 (fun e d n t l g h=>ArithmeticCheckerFacts.fact_bounded _ _ _ _)
 (fun e z d n t l g h E=>ltac:(unfold scope;repeat rewrite E;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold scope;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold scope;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity)).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem collect G p W R d n t l g h (M:derives G(models p))(B:derives G(model0 W R(Succ W)))
 (oldcap:derives G(Le(p 1)W))(newcap:derives G(Le(lim(rank p))W))(D:derives G(entry(pars p)d n t l g h)):
 derives G(raw R(Succ W)Scope[n;t]).
Proof.
 eapply (ArithmeticRankedOccurrenceInduction.run G motive(table p W R)d n t l g h);[get M| |exact D].
 intros K f mv q s d' n' t' l' g' h' locals ed en et el eg eh tests children ih out.
 pose (e:=ren f(table p W R));pose proof(mv _ B)as rb;rewrite ArithmeticCheckerFacts.model_rename in rb.
 pose proof(mv _ (and_left _ _ _ M))as ob;rewrite ArithmeticCheckerFacts.model_rename in ob.
 pose proof(mv _ newcap)as cap;cbn [rename_formula] in cap;rewrite ArithmeticScopeCarrier.scope_limit_rename in cap.
 assert (fit:derives K(Le(invoke Scope[s 1;source q s])(rn f W))).
 { eapply (ArithmeticScopeCarrier.head_bound K(rn f(rank p))(rn f W));[exact cap|eapply left_equality;[apply symmetry;exact en|exact(ArithmeticRankedCompactRows.field K e d' n' t' l' g' h' 1 out)]|
 eapply left_equality;[apply symmetry;exact et|exact(ArithmeticRankedCompactRows.field K e d' n' t' l' g' h' 2 out)]]. }
 assert (original:derives K(raw(rn f R)(Succ(rn f W))Scope[s 1;source q s])).
 { destruct q as [v|v|v].
   - eapply ArithmeticModelCarrier.original_fact;[exact(mv _ oldcap)|exact ob|exact rb|exact children].
   - destruct v;destruct ih as [lh rh];(eapply ArithmeticScopeConstructors.node;[exact rb|exact lh|exact rh|exact fit]).
   - destruct v;destruct ih as [lh rh];(eapply ArithmeticScopeConstructors.node;[exact rb|exact lh|exact rh|exact fit]). }
 eapply ArithmeticFactTransport.transport;[|exact original];repeat first[split|exact en|exact et|exact tt].
Qed.
End ArithmeticFusedOccurrenceCopyRankScope.
Print Assumptions ArithmeticFusedOccurrenceCopyRankScope.collect.
