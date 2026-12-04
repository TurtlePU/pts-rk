(** Derive the depth, scope and tape allowances for each original binder.
    Match the decoded destination numeral from a selected image to the one
    already carried by the active frame. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticNaturalFunctionality ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticDigitBounds.
From ManuscriptFundedBinders Require Shape Frame Guards Views.
From ManuscriptFundedStructural Require Stage Rank.
From ManuscriptCutOffset Require Actions.
From ManuscriptFundedImages Require Image Packet.
From ManuscriptFundedBetaEndpoint Require Depths.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppDescent CutBranches.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation rr e op xs:=(fact(e 2)(Succ(e 1))op xs).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem generate G mode e w tape seed base g n m t (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (fee:derives G(Fees.conditions e))(roots:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (orig:derives G(rr e Natural[w 0;n]))(dest:derives G(row e Natural[w 2;m]))(sc:derives G(rr e Scope[n;t])):
 derives G(Packet.result mode e w m t).
Proof.
 pose(d:=Image.depths _ mode e w tape seed base g n setup geo roots trace orig).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (and_left _ _ _(and_left _ _ _ setup))(Depth.current d)dest).
 eapply(Packet.read _ _ _ _ _ _ _ (Image.select G mode e w tape seed base g n t setup geo fee roots trace orig sc)).
 intros J f mv y fit action scope;rewrite Packet.moved.
 eapply Packet.put;[exact fit|exact action|exact(two_equal _ _ _ _ _ _ _ _ (mv _ eq)(eq_reflexivity _ _)scope)].
Qed.
Lemma aligned_index G mode e w base n (evidence:Depth.facts G mode e w base n):
 derives G(Le(w 5)n).
Proof. destruct mode;[eapply right_equality;[apply ArithmeticEquality.symmetry;exact(Depth.alignment evidence)|apply successor_right;exact(Depth.cutoff evidence)]|exact(Depth.cutoff evidence)]. Qed.
Lemma target_size G mode e w base n (evidence:Depth.facts G mode e w base n)
 (base_bound:derives G(Le base(e 1)))(n_bound:derives G(Le n(e 1))):
 derives G(Le(Depth.target mode w base n)(Add(e 1)(e 1))).
Proof. destruct mode;apply ArithmeticAdditionOrder.monotone;first[exact base_bound|exact n_bound|exact(Depth.crossings evidence)|exact(and_right _ _ _(Depth.amount evidence))]. Qed.
Section Data.
Context {G k mode e v s a ps n g tape w m}(D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m).
Definition view:=Views.read G k mode e w a(v 3)(Stage.syntax D).
Definition depth_eq:=and_left _ _ _ view.
Definition context_eq:=and_left _ _ _(and_right _ _ _ view).
Definition guard:=Guards.original _ _ _ _ _(Stage.guard D).
Definition at_depth:=two_equal _ _ _ _ _ _ _ _ depth_eq(eq_reflexivity _ _)(fst(fst guard)).
Definition dec:=Stage.decoded D(a 2)at_depth.
Definition dm_eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (Stage.dest D)(Depth.current dec)(Stage.num D).
Definition cut_index:derives G(Le(w 5)(a 2)).
Proof. exact(aligned_index _ _ _ _ _ _ dec). Qed.
Definition strict:derives G(Le(Succ(w 5))(e 1)):=
 transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut_index)(Workspace.field _ _ _ _ _ 1(snd(fst guard))).
Definition size:derives G(Le m(Add(e 1)(e 1))).
Proof.
 eapply left_equality;[exact dm_eq|]. apply(target_size _ _ _ _ _ _ dec).
 - exact(Workspace.field _ _ _ _ _ 1(and_left _ _ _(Stage.roots D))).
 - exact(Workspace.field _ _ _ _ _ 1(fst(fst guard))).
Qed.
Definition m_paid:=transitive _ _ _ _ size(transitive _ _ _ _ (ArithmeticTermTowerBounds.sum_bound G(e 1)(e 1)(e 1)(reflexive _ _)(reflexive _ _))
 (Depths.stage G 2 _ _ ltac:(lia)(and_left _ _ _(Stage.fees D)))).
Definition outer:Frame.layer G mode e w tape(v 6)m:=
 (((((Stage.history D),fun i (h:i<13)=>Stage.fields D i ltac:(lia)),Stage.tape_paid D _ at_depth),Stage.num D),Stage.context_row D).
Definition table:derives G(Actions.physical e):=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(Stage.geometry D))))).
Definition inner dm l A (dr:derives G(row e Natural[dm;Succ m]))(dc:derives G(Le dm(e 7)))
 (lift:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))(lc:derives G(Le l(e 7)))
 (image:derives G(CutSpine.act_term mode e(w 5)(w 4)(a 4)A))(scope:derives G(row e Scope[m;A])):=
 Frame.append G k mode e v w a ps tape m dm A l(Stage.geometry D)(Stage.setup D)(Stage.guard D)depth_eq context_eq
 (Stage.history D)(fun i (h:i<13)=>Stage.fields D i ltac:(lia))strict(and_left _ _ _(Bill.paid _ _ (Stage.geometry D)(Stage.fees D)))
 (Depths.context_fee _ _(Stage.fees D))(Depths.stage G 256 _ _ ltac:(lia)(and_left _ _ _(and_right _ _ _(Stage.fees D))))
 (Stage.children D)(Stage.num D)(Stage.context_row D)dr lift image scope m_paid dc lc.
End Data.
