(** Write an application at the two tagger outputs of its original node.
    The two input certificates refer to the full operator and operand at
    physical children zero and one. Their six proof numbers may differ
    from the original proof numbers. *)
From Stdlib Require Import List.
From ManuscriptSourceWrites Require ApplicationWrite FormationWrite.
From ManuscriptComparisonCases Require CaseContext PairLevel.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptSourceTyping Require PhysicalWrites Faithful.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptUntaggedEquality Require StagePrices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pair:=CertificateLabels.paired.
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments CaseContext.fields {G e tags p d C s T x l k a b}.
Definition registers (a t:nat->term) D E ac bc A B cp cq i j r k:=
 nth k[a 2;D;E;ac;bc;A;B;t 9;t 11;cp;cq;i;j;r]Zero.
Lemma wires G V H L K n D E c s x l m T g
 (one:derives G(Eq s x))(two:derives G(Eq l m))(P:derives G(pair L K V H n D E c s l T g)):
 derives G(pair L K V H n D E c x m T g).
Proof.
 apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;T;g]);[repeat split;first[exact one|apply eq_reflexivity|exact tt]|exact(and_left _ _ _ P)].
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)two(and_right _ _ _ P)).
Qed.
Section AtNode.
Variables (G:list formula)(e:nat->term)(tags c d C s T x l:term)(a t:nat->term).
Variable view:CaseContext.site G e tags c d C s T x l SubjectTags.application_case a t.
Variables D E ac bc A B cp cq i j r S J Y N W R V H L K:term.
Let v:=registers a t D E ac bc A B cp cq i j r.
Let Q:=e 0. Let O:=e 1.
Context (dst:derives G(model W R(Succ W)))(small:derives G(TypingProgram.model S O(Succ Q)J))
 (six:derives G(TypingProgram.model V R(Succ W)H))(saved:derives G(CertificateLabels.model Y N))
 (labels:derives G(CertificateLabels.model L K))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (operator:derives G(ApplicationWrite.fn Y N S J v(t 10)))(operand:derives G(ApplicationWrite.arg Y N S J v(t 12)))
 (numbers:derives G(ApplicationWrite.grades Q O v)).
Theorem from_scopes base Z (old:derives G(model Q O(Succ Q)))
 (qb:derives G(Le Q base))(sb:derives G(Le S base))(yb:derives G(Le Y base))
 (room:derives G(Le(it StagePrices.raw base)W))
 (arg_scope:derives G(fact O(Succ Q)Scope[a 2;t 11]))(body_scope:derives G(fact O(Succ Q)Scope[Succ(a 2);B]))
 (use:forall I f U,mv G I f -> derives I(Le U(rn f W)) ->
   derives I(ApplicationWrite.cut(rn f W)(rn f R)(act f v)U) ->
   derives I(pair(rn f L)(rn f K)(rn f V)(rn f H)(rn f(a 2))(rn f D)(rn f E)(rn f(ApplicationWrite.proof v))
    (rn f x)(rn f l)U(rn f j)) -> derives I(rename_formula f Z)):derives G Z.
Proof.
 eapply(ApplicationWrite.from_scopes G Q O S J Y N base W R V H L K v(t 10)(t 12)Z old dst small six saved labels
  qb sb yb room vfit lfit operator operand numbers arg_scope body_scope).
 intros I f U move bound cut written;apply(use I f U move bound cut).
 pose proof(move _ (SelectedNode.full view))as sx. pose proof(move _ (SelectedNode.labels view))as sl.
 change(derives I(Eq(rn f(TypingProgram.ap(t 9)(t 11)))(rn f x)))in sx.
 change(derives I(Eq(rn f(TypingProgram.ap(t 10)(t 12)))(rn f l)))in sl.
 unfold TypingProgram.ap in sx,sl;rewrite ArithmeticBinaryConstructors.binary_rename in sx,sl.
 unfold ApplicationWrite.proof;rewrite LabelViews.code_ren.
 exact(wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sl written).
Qed.
Theorem at_formation h k z p q ax ay X hx A' hy g'
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (first:derives G(Faithful.formed Q O tags d C T ax p X hx j))(chosen:derives G(Faithful.formed Q O tags d C T ay q A' hy g'))
 (qw:derives G(Le Q W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (sub:derives G(ApplicationWrite.cut W R v X)):
 derives G(pair L K V H(a 2)D E(ApplicationWrite.proof v)x l A' g').
Proof.
 pose(old:=Resources.original _ _ (and_left _ _ _ md)).
 pose(P:=ApplicationWrite.from_cut G Q O S J Y N W R V H L K v(t 10)(t 12)X old dst small six saved labels
  qw sw yw vfit lfit operator operand numbers sub).
 pose(parent:=wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SelectedNode.full view)(SelectedNode.labels view)P).
 pose(depth:=two_equal _ _ _ _ _ _ _ _ (fst(CaseContext.fields view))(eq_reflexivity _ _)
  (CaseContext.number _ _ _ _ _ (SelectedNode.premises view))).
 exact(FormationWrite.at_formation G e tags h k z d C T ax ay p q X hx A' hy j g' (a 2)L K V H D E
  (ApplicationWrite.proof v)x l md span paid digit hp hq depth first chosen parent).
Qed.
End AtNode.
Print Assumptions from_scopes.
Print Assumptions at_formation.
