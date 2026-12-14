(** Run the two actual application-child comparisons against a single
    height history, then store the dependent result at the parent digit. *)
From Stdlib Require Import List Lia.
From ManuscriptGeneratedComparison Require PhysicalRead CommonSlot SetupQuery.
From ManuscriptHeightComparison Require History.
From ManuscriptSourceStageTyping Require ComparisonQuery ComparisonRows ApplicationPair.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptApplicationComparison Require Application.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptUntaggedEquality Require Occurrence SourceBase SourceDigit PriorOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds ArithmeticWorkerBodyEnvironment
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation ap := (binary TApp).
Local Abbreviation pi := (binary TPi).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition key (a:nat->term) := pair_term(nc 6)(codes[a 0;a 1;a 4;a 5;a 6;a 7]).
Definition code (a u:nat->term) := pair_term(tj(a 0)(a 1)(ap(a 6)(a 7))(a 8))
 (pair_term(key a)(codes[u 0;u 1])).
Definition children (e:nat->term) tags (a u:nat->term) :=
 And(fact(e 1)(Succ(e 0))Tree[u 0;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))])
 (And(fact(e 1)(Succ(e 0))Tree[u 1;tj(a 0)(a 1)(a 7)(a 4)])
 (And(SubjectTags.row(Storage.ceiling(e 0))tags(u 0)(u 2)(u 3))
 (SubjectTags.row(Storage.ceiling(e 0))tags(u 1)(u 4)(u 5)))).
Lemma aligned G Q R p d D t A d' D' t' (src:derives G(fact R(Succ Q)Tree[p;tj d D t A]))
 (dep:derives G(Eq d d'))(ctx:derives G(Eq D D'))(subj:derives G(Eq t t')):
 derives G(fact R(Succ Q)Tree[p;tj d' D' t' A]).
Proof.
 exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
   (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _ dep ctx subj(eq_reflexivity _ _))src).
Qed.
Theorem from_history G e tags a b u v h k z parent
 (q:=SetupQuery.query e tags)(rank:=Add h k)
 (services:derives G(Resources.data e))
 (rw:derives G(Le(it 768(e 0))(e 3)))(sw:derives G(Le(it 768(e 0))(e 5)))
 (slot:derives G(Le(CommonSlot.start q rank)(e 11)))(at_start:derives G(CommonSlot.mark q rank z))
 (pay:derives G(Le(it 16384 z)parent))
 (ih:derives G(ManuscriptHeightComparison.History.prior q(e 18)(e 19)rank))
 (left:derives G(Depth.tree(e 18)(e 19)(code a u)h))(right:derives G(Depth.tree(e 18)(e 19)(code b v)k))
 (dep:derives G(Eq(a 0)(b 0)))(ctx:derives G(Eq(a 1)(b 1)))
 (subj:derives G(Eq(ap(a 6)(a 7))(ap(b 6)(b 7))))
 (cl:derives G(FormationSites.premises(e 0)(e 1)ArithmeticCheckerRules.rule_application a))
 (cr:derives G(FormationSites.premises(e 0)(e 1)ArithmeticCheckerRules.rule_application b))
 (ltree:derives G(children e tags a u))(rtree:derives G(children e tags b v)):
 derives G(ComparisonQuery.output(Occurrence.sites e)parent(a 2)(a 8)(b 8)(ap(u 2)(u 4))(ap(v 2)(v 4))).
Proof.
 pose(md:=Resources.depth _ _ services). pose(sg:=Resources.tower _ _ services).
 pose(dn:=and_left _ _ _(ApplicationPair.inspect _ _ _ _ cl)).
 pose(LF:=and_left _ _ _ ltree). pose(ltail:=and_right _ _ _ ltree).
 pose(RF:=and_left _ _ _ rtree). pose(rtail:=and_right _ _ _ rtree).
 pose(LA:=and_left _ _ _ ltail). pose(RA:=and_left _ _ _ rtail).
 pose(ltags:=and_right _ _ _ ltail). pose(rtags:=and_right _ _ _ rtail).
 pose(depth:=symmetry _ _ _ dep). pose(context_eq:=symmetry _ _ _ ctx).
 pose(F:=aligned _ _ _ _ _ _ _ _ _ _ _ RF depth context_eq
   (symmetry _ _ _(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj))).
 pose(A:=aligned _ _ _ _ _ _ _ _ _ _ _ RA depth context_eq
   (symmetry _ _ _(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj))).
 pose(fn:=ComparisonRows.registers(u 0)(v 0)(a 0)(a 1)(a 6)(pi(a 4)(a 5))(pi(b 4)(b 5))(a 2)(u 2)(u 3)(v 2)(v 3)z).
 pose(arg:=ComparisonRows.registers(u 1)(v 1)(a 0)(a 1)(a 7)(a 4)(b 4)(a 2)(u 4)(u 5)(v 4)(v 5)z).
 assert(functions:derives G(PhysicalRead.rows q fn)).
 { exact(and_intro _ _ _ LF(and_intro _ _ _ F(and_intro _ _ _ dn(and_intro _ _ _ (and_left _ _ _ ltags)(and_left _ _ _ rtags))))). }
 assert(args:derives G(PhysicalRead.rows q arg)).
 { exact(and_intro _ _ _ LA(and_intro _ _ _ A(and_intro _ _ _ dn(and_intro _ _ _ (and_right _ _ _ ltags)(and_right _ _ _ rtags))))). }
 assert(Lkids:forall i p, nth_error[u 0;u 1]i=Some p -> derives G(PhysicalRead.credit true(e 18)(e 19)p h)).
 { intros i p at_i;eapply PhysicalRead.physical_child;[exact at_i|exact md|exact left]. }
 assert(Rkids:forall i p, nth_error[v 0;v 1]i=Some p -> derives G(PhysicalRead.credit true(e 18)(e 19)p k)).
 { intros i p at_i;eapply PhysicalRead.physical_child;[exact at_i|exact md|exact right]. }
 pose(operator:=PhysicalRead.at_slot G q fn _ _ _ h k z true true eq_refl sg slot at_start ih functions
    (Lkids 0 (u 0)eq_refl)(Rkids 0(v 0)eq_refl)).
 pose(operand:=PhysicalRead.at_slot G q arg _ _ _ h k z true true eq_refl sg slot at_start ih args
    (Lkids 1 (u 1)eq_refl)(Rkids 1(v 1)eq_refl)).
 pose(fixed:=Resources.fixed _ _ services). pose(room:=and_right _ _ _(and_right _ _ _ fixed)).
 assert(prior:derives G(Le(Occurrence.position e Zero)(CommonSlot.start q rank))).
 { eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|].
   apply ArithmeticAdditionCancellation.extend_right. }
 pose(first:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ sg prior slot
   (and_left _ _ _(and_right _ _ _ fixed))at_start).
 pose(envelope:=and_right _ _ _(and_right _ _ _ room)).
 pose(P:=Application.from_children G(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z a b (u 0)(v 0)(u 2)(v 2)(u 4)(v 4)
   (Resources.original _ _ services)(and_left _ _ _(and_left _ _ _ fixed)) rw sw
   (transitive _ _ _ _ (and_left _ _ _ envelope)first)
   (transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ envelope))first)dep subj cl cr LF RF operator operand).
 apply and_intro;[exact(and_left _ _ _ P)|].
 exact(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ P)(transitive _ _ _ _ (Application.fits G z)pay)).
Qed.
Print Assumptions from_history.
