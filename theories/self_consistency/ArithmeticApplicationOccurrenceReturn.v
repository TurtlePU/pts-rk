(** An application and its two operands keep the same action word. A beta
    return records the actual caller, both computed operands and the very
    substitution that produced the returned raw term and its decoration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticApplicationOccurrenceRoutes ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteBudget ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassBeta ArithmeticLiftedCopyBridge ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticOccurrenceRouteSupply.
Module ArithmeticApplicationOccurrenceReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation paired:=ArithmeticApplicationOccurrenceRoutes.paired.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation layout:=ArithmeticOccurrenceRouteSupply.layout.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation appnode:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in get v].
Definition source (X:settings) p z d w n (D:term) f x (T:term) (s:fs) m u a:=live p z d w n (app f x)(mark (s 5)(s 10)(s 12)) m u a.
Definition at_site X p z d w n D f x T s m y b v c:=And (paired X p z d w n D f x T s m y b v c)(source X p z d w n D f x T s m (app y v)(mark (s 5) b c)).
Definition first G X p z H n D f x T s (M:derives G (funds p z H))(B:derives G (Le (ArithmeticRankStampWitness.carrier(obs X)) z))(O:derives G (orig X n D f x T s)):derives G (at_site X p z Zero Zero n D f x T s n f (s 10) x (s 12)).
Proof.
 apply and_intro;[eapply ArithmeticApplicationOccurrenceRoutes.begin;[exact M|exact B|exact O]|].
 eapply ArithmeticOccurrenceRouteLive.start;[exact M|eapply (ArithmeticApplicationOccurrenceRoutes.fields G X z n D (app f x)(s 5)(mark (s 5)(s 10)(s 12)) Zero);[exact B|pose proof (and_right _ _ _ (and_right _ _ _ O)) as V;get V]].
Defined.
Definition copied G X p z H d w n D f x T s m y b v c k e h yy bb vv cc (M:derives G (funds p z H))(D0:derives G (Le (Succ d) H))(CM:derives G (ArithmeticOccurrenceCopyDescent.models (copybox p)))
 (O:derives G (at_site X p z d w n D f x T s (Succ m) y b v c))(E:derives G (moves (copybox p) k e h (app y v)(mark (s 5)b c)(app yy vv)(mark (s 5)bb cc))):
 derives G (at_site X p z (Succ d)(append (width z)d w k e h) n D f x T s m yy bb vv cc).
Proof. apply and_intro;[eapply and_right;exact (ArithmeticApplicationOccurrenceRoutes.copy G X p z H d w n D f x T s m y b v c k e h yy bb vv cc (s 5) M D0 CM (and_left _ _ _ O) E)|eapply ArithmeticOccurrenceRouteLive.copy;[exact M|exact D0|eapply and_right;exact O|exact E]]. Defined.
Definition configuration (p:fs) B H L:=layout B H (p 11)(p 12)(box p 5)(p 13)(box p 0)(box p 1) L.
Definition ceiling (p:fs) B:=ArithmeticOccurrenceRouteSupply.size B (p 11)(box p 5)(box p 0).
Definition advanced X fp z i w n D f x T origs (s r:fs):=paired X fp z (Succ i) w n D f x T origs (s 1)(lam (r 2)(r 3))(r 4)(r 6)(r 7).
Definition operands G X p B H L i w n D f x T origs A d old s r (M:derives G (funds (configuration p B H L)(ceiling p B) H))(D0:derives G (Le (Succ i) H))
 (O:derives G (paired X (configuration p B H L)(ceiling p B) i w n D f x T origs (s 1)(s 2)(s 4)(s 3)(s 5)))(C:derives G (call (deco A) p d old s r)):
 derives G (advanced X (configuration p B H L)(ceiling p B) i w n D f x T origs s r).
Proof. pose proof (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ C) as ee.
 eapply ArithmeticApplicationOccurrenceRoutes.sweep;[exact M|exact D0|exact O|eapply and_left;exact ee|eapply and_right;exact ee].
Defined.
Definition returned X fp z i w n D f x T origs s (r:fs) a:=And (advanced X fp z i w n D f x T origs s r)
 (And (source X fp z (Succ i) w n D f x T origs (s 1)(r 9) a)(moves (copybox fp) Zero (r 6)(r 7)(r 3)(r 11)(r 9) a)).
Theorem beta G X p q B H L i w n D f x T origs A d old s r P C a h (M:derives G (funds (configuration p B H L)(ceiling p B) H))(D0:derives G (Le (Succ i) H))
 (O:derives G (And (paired X (configuration p B H L)(ceiling p B) i w n D f x T origs (s 1)(s 2)(s 4)(s 3)(s 5))(source X (configuration p B H L)(ceiling p B) i w n D f x T origs (s 1)(app (s 2)(s 3))(mark (s 10)(s 4)(s 5)))))
 (S:site G (deco A) p q d (appnode old) s (r 9))(D1:derives G (edges q old s r))(K:derives G (call (deco A) p d old s r))(F:frame G p old s d r P)(V:derives G (cert (worker p s r d) C a h))(N:derives G (post p s r d a h)):
 derives G (returned X (configuration p B H L)(ceiling p B) i w n D f x T origs s r a).
Proof.
 pose proof (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)) as ready;pose proof (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ K) as child.
 apply and_intro;[eapply operands;[exact M|exact D0|eapply and_left;exact O|exact K]|apply and_intro].
 - eapply ArithmeticOccurrenceRouteLive.sweep;[exact M|exact D0|eapply and_right;exact O|].
   exact (ArithmeticLiftedPassBeta.install_beta _ _ _ _ _ _ _ _ _ _ _ ready D1 F V N (ArithmeticUniformSweepSite.parent S)(and_left _ _ _ child)(and_right _ _ _ child)).
 - apply and_intro;[pose proof (ArithmeticLiftedCopyBridge.raw_equations _ _ _ _ _ _ ready D1) as eq;eapply ArithmeticLiftedPassBeta.switch;[eapply and_right;exact eq|eapply and_left;exact eq|exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)]|exact (ArithmeticLiftedCopyBridge.fixed _ _ _ _ _ _ _ _ _ _ _ ready D1 F V)].
Qed.
End ArithmeticApplicationOccurrenceReturn.
Print Assumptions ArithmeticApplicationOccurrenceReturn.beta.
