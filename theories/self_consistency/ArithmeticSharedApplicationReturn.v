(** Replay a reached beta site's two child edges, whole edge and contractum
    substitution in the common funded route graph. The history's copy
    observer may be strictly smaller than the route's copy observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticApplicationOccurrenceRoutes ArithmeticApplicationOccurrenceReturn ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticSharedOccurrenceRoutes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticLiftedPassProgram ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassRows ArithmeticLiftedPassBeta ArithmeticLiftedCopyBridge.
Module ArithmeticSharedApplicationReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation fs:=(nat->term).
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation appnode:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation pbox:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation avail:=ArithmeticSharedOccurrenceRoutes.available.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation edge:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation pass:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation paired:=ArithmeticApplicationOccurrenceRoutes.paired.
Local Abbreviation source:=ArithmeticApplicationOccurrenceReturn.source.
Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned.
Local Ltac get M:=first [exact M|exact (and_left _ _ _ M)|let v:=constr:(and_right _ _ _ M) in get v].
Definition observers (p:fs):=box (p 11)(p 12)(pbox p 5)(p 13).
Definition shared (p q o:fs) z B H:=avail o (observers p) q z B H (pbox p 0)(pbox p 1).
Definition change_pass G R W T V n t l u a (A:derives G (Eq R T))(B:derives G (Eq W V))(E:derives G (pass R W n t l u a)):derives G (pass T V n t l u a).
Proof.
 pose proof (eq_subst G R T (pass (Var 0)(shift_term W)(shift_term n)(shift_term t)(shift_term l)(shift_term u)(shift_term a)) A) as x;pose proof (eq_subst G W V (pass (shift_term T)(Var 0)(shift_term n)(shift_term t)(shift_term l)(shift_term u)(shift_term a)) B) as y;unfold inst in x,y;rewrite !ArithmeticLiftedPassProgram.fact_sub in x,y;cbn [subst_term replace_zero] in x,y;rewrite !instantiate_shift_term in x,y;exact (y (x E)).
Defined.
Definition graph G p q o z B H n t l u a (M:derives G (shared p q o z B H))(E:derives G (ArithmeticLiftedPassRows.edge p n t l u a)):derives G (pass (q 6)(q 7) n t l u a).
Proof. eapply change_pass;[apply symmetry;get M|apply symmetry;get M|exact E]. Defined.
Theorem beta G X p q fp init B z H i w n D f x T origs A d old s r P C a h
 (M:derives G (shared p fp init z B H))(D0:derives G (Le (Succ i) H))
 (O:derives G (And (paired X fp z i w n D f x T origs (s 1)(s 2)(s 4)(s 3)(s 5))(source X fp z i w n D f x T origs (s 1)(app (s 2)(s 3))(mark (s 10)(s 4)(s 5)))))
 (S:site G (deco A) p q d (appnode old) s (r 9))(D1:derives G (edge q old s r))(K:derives G (call (deco A) p d old s r))(F:frame G p old s d r P)(V:derives G (cert (worker p s r d) C a h))(N:derives G (post p s r d a h)):
 derives G (returned X fp z i w n D f x T origs s r a).
Proof.
 pose proof (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)) as ready;pose proof (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ K) as child.
 apply and_intro;[eapply ArithmeticApplicationOccurrenceRoutes.sweep;[get M|exact D0|eapply and_left;exact O|eapply graph;[exact M|eapply and_left;exact child]|eapply graph;[exact M|eapply and_right;exact child]]|apply and_intro].
 - eapply ArithmeticOccurrenceRouteLive.sweep;[get M|exact D0|eapply and_right;exact O|];eapply graph;[exact M|]. exact (ArithmeticLiftedPassBeta.install_beta _ _ _ _ _ _ _ _ _ _ _ ready D1 F V N (ArithmeticUniformSweepSite.parent S)(and_left _ _ _ child)(and_right _ _ _ child)).
 - eapply (ArithmeticOccurrenceCopyCarrier.transfer G (observers p));[get M|]. apply and_intro;[pose proof (ArithmeticLiftedCopyBridge.raw_equations _ _ _ _ _ _ ready D1) as eq;eapply ArithmeticLiftedPassBeta.switch;[eapply and_right;exact eq|eapply and_left;exact eq|exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)]|exact (ArithmeticLiftedCopyBridge.fixed _ _ _ _ _ _ _ _ _ _ _ ready D1 F V)].
Qed.
End ArithmeticSharedApplicationReturn.
Print Assumptions ArithmeticSharedApplicationReturn.beta.
