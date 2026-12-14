(** At an arbitrary firing, a source query has exactly two physical
    predecessors. The retained head is in the returned lambda body.
    At the selected variable the query follows the caller's argument.
    Neither premise specifies a reading or an output grade. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOccurrenceCopyCarrier ArithmeticStampCopySupply ArithmeticFactTransport ArithmeticOccurrenceRouteAlternatives ArithmeticFusedSymbolicSelectedCopy ArithmeticFusedOccurrenceCopyTreeLive ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticLiftedPassEdges
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticFusedOccurrenceCopyFlow ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyRoot
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep
 ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticFusedSymbolicInnerApplication ArithmeticSharedApplicationReturn ArithmeticOffsetSubstitutionSetup
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyBetaEdge.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation asked:=ArithmeticFusedOccurrenceCopyRoot.requested.
Definition origins Q p cb (s r:fs) i j:=
 And(Imp(shape true(r 3))(key Q true p(Succ(s 1))(r 3)(r 11)i j))
 (Imp(picked cb Zero(r 3))(Imp(shape true(r 6))(key Q true p(s 1)(s 3)(s 5)i j))).
Definition routes G Q p cb (s r:fs) n t l:=forall K f i j,ext G K f->
 derives K(Le i(rank(ren f p)))->derives K(Le j(rank(ren f p)))->
 derives K(key Q true(ren f p)(rn f n)(rn f t)(rn f l)i j)->
 derives K(origins Q(ren f p)(ren f cb)(ren f s)(ren f r)i j).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition apply_sources G Q p cb (s r:fs)i j
 (I:derives G(Le i(rank p)))(J:derives G(Le j(rank p)))(H:derives G(origins Q p cb s r i j))
 (L:derives G(local Q p(Succ(s 1))(r 3)(r 11)))(R:derives G(answers Q p(s 1)(s 3)(s 5)(r 6)(r 7))):
 derives G(And(asked true(pars p)(Succ(s 1))(r 3)(r 11)i j)
 (Imp(picked cb Zero(r 3))(asked true(pars p)(s 1)(r 6)(r 7)i j))).
Proof.
 apply and_intro.
 - apply imp_intro;eapply imp_elim;[|apply here].
   eapply ArithmeticFusedOccurrenceCopyRequests.use;[apply under;eapply and_right;exact L|apply under;exact I|apply under;exact J|].
   eapply imp_elim;[apply under;eapply and_left;exact H|apply here].
 - apply imp_intro,imp_intro;eapply imp_elim;[|apply here].
   eapply ArithmeticFusedOccurrenceCopyRequests.use;[do 2 apply under;exact R|do 2 apply under;exact I|do 2 apply under;exact J|].
   eapply imp_elim;[eapply imp_elim;[do 2 apply under;eapply and_right;exact H|apply under,here]|apply here].
Defined.
Theorem response G Q p cb old (s r:fs) d P a h t l
 (F:frame G p old s d r P)(C:derives G(align s r))(M:derives G(cm cb))
 (copy:derives G(move cb Zero(r 6)(r 7)(r 3)(r 11)(r 9)a))(step:derives G(post p s r d a h))
 (L:derives G(local Q p(Succ(s 1))(r 3)(r 11)))(R:derives G(answers Q p(s 1)(s 3)(s 5)(r 6)(r 7)))
 (route:routes G Q p cb s r(s 1)t l):derives G(answers Q p(s 1)t l(r 9)a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j mv I J key0.
   pose (F0:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F).
   pose (O:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F0).
   pose proof (mv _ M) as M0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in M0.
   pose proof (mv _ copy) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
   pose proof (mv _ step) as dt;rewrite ArithmeticUniformSweepBeta.post_ren in dt.
   pose proof (mv _ L) as left0;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren in left0.
   pose proof (mv _ R) as rt;unfold answers in rt;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in rt.
   pose (active:=apply_sources K Q(ren f p)(ren f cb)(ren f s)(ren f r)i j I J (route K f i j mv I J key0) left0 rt).
   eapply (ArithmeticFusedOccurrenceCopyRoot.propagate_kind K true (pars(ren f p))(ren f p)(ren f p)(ren f cb)
     (rn f(s 1))(rn f(r 6))(rn f(r 7))(rn f(s 7))(rn f(r 8))(Succ(rn f(s 1)))(rn f d)(rn f(r 3))(rn f(r 11)) i j Zero (Succ(rn f(s 1)))(rn f(s 1))(rn f(r 9))(rn f a)(rn f d)(rn f(s 10))(rn f h));
   [get O|exact O|exact O|exact M0|eapply and_left;exact active|eapply and_right;exact active|
   eapply and_left;exact (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F0)|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ F0)|exact cp| |get dt].
   eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F0)].
   repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact (mv _ C)].
Qed.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Definition from_shared G A Q p q fp init base bound clock d old s r P C a h t l
 (room:derives G(shared p fp init base bound clock))(S:site G(observed A Q)p q d(op old)s(r 9))
 (E:derives G(edges q old s r))(V:derives G(call(observed A Q)p d old s r))(F:frame G p old s d r P)
 (cp:derives G(cert(worker p s r d) C a h))(step:derives G(post p s r d a h))
 (sources:routes G Q p(box fp)s r(s 1)t l):derives G(answers Q p(s 1)t l(r 9)a).
Proof.
 pose (prices:=ArithmeticFusedOccurrenceCopyMotive.compare G (ArithmeticFusedOccurrenceCopyDeep.nested A Q) Q p q d old s r P S V F).
 pose (event:=ArithmeticFusedOccurrenceCopyFlow.Firing G fp p q s r d old P
   (ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested A Q)Q))
   init base bound clock C a h room S E F prices cp).
 eapply (response G Q p(box fp)old s r d P a h t l);[exact F|exact prices|exact (ArithmeticFusedOccurrenceCopyFlow.models _ _ event)|exact (ArithmeticFusedOccurrenceCopyFlow.copied _ _ event)|exact step|
 exact (ArithmeticFusedOccurrenceCopyDeep.at_body G A Q p d old s r P V F)|exact (ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ V)|exact sources].
Defined.
(** The actual worker already provides both syntax and decorated-copy
    tables over the same syntactic carrier. No common history table is
    needed when reading this particular firing. *)
Definition tables p (s r:fs) d C:=ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(worker p s r d))C.
Definition inner G p d old s r P C a h (F:frame G p old s d r P)(cp:derives G(cert(worker p s r d)C a h)):
 derives G(And(cm(tables p s r d C))(move(tables p s r d C)Zero(r 6)(r 7)(r 3)(r 11)(r 9)a)).
Proof.
 apply and_intro;apply and_intro;
 [exact (ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ F)|eapply and_left;exact cp|
 exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ F)|eapply and_left;eapply and_right;exact cp].
Defined.
Definition from_certificate G A Q p q d old s r P C a h t l
 (S:site G(observed A Q)p q d(op old)s(r 9))(V:derives G(call(observed A Q)p d old s r))(F:frame G p old s d r P)
 (cp:derives G(cert(worker p s r d) C a h))(step:derives G(post p s r d a h))
 (sources:routes G Q p(tables p s r d C)s r(s 1)t l):derives G(answers Q p(s 1)t l(r 9)a).
Proof.
 pose (act:=inner G p d old s r P C a h F cp).
 eapply response;[exact F|exact (ArithmeticFusedOccurrenceCopyMotive.compare G (ArithmeticFusedOccurrenceCopyDeep.nested A Q) Q p q d old s r P S V F)|
 eapply and_left;exact act|eapply and_right;exact act|exact step|exact (ArithmeticFusedOccurrenceCopyDeep.at_body G A Q p d old s r P V F)|
 exact (ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ V)|exact sources].
Defined.
Definition selected G cb k x e t b u a (M:derives G(cm cb))(C:derives G(move cb k x e t b u a))
 (P:derives G(picked cb k t)):derives G(And(Eq u x)(Eq a e)).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true cb k t Zero Zero Zero);[exact P|].
 intros K f s mv bound name;pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ C) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 assert (variable:derives K(move(ren f cb)(rn f k)(rn f x)(rn f e)(unary TVar(s 0))(rn f b)(rn f u)(rn f a))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];
   repeat first[split|exact tt|apply eq_reflexivity|eapply and_left;exact name]. }
 exact (ArithmeticFusedSymbolicSelectedCopy.variable K (ren f cb)(rn f k)(s 0)(rn f x)(rn f e)(rn f b)(rn f u)(rn f a)mm (and_right _ _ _ name) variable).
Defined.
Theorem selected_subtree G A Q p cb d old (s r:fs) a
 (V:derives G(call(observed A Q)p d old s r))(M:derives G(cm cb))
 (C:derives G(move cb Zero(r 6)(r 7)(r 3)(r 11)(r 9)a))(P:derives G(picked cb Zero(r 3))):
 derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p(s 1)(r 9)a).
Proof.
 pose (same:=selected G cb Zero(r 6)(r 7)(r 3)(r 11)(r 9)a M C P).
 eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply symmetry;eapply and_left;exact same|apply symmetry;eapply and_right;exact same|].
 eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;do 2 eapply and_right;exact V.
Qed.
End ArithmeticFusedOccurrenceCopyBetaEdge.
Print Assumptions ArithmeticFusedOccurrenceCopyBetaEdge.from_certificate.
Print Assumptions ArithmeticFusedOccurrenceCopyBetaEdge.selected_subtree.
