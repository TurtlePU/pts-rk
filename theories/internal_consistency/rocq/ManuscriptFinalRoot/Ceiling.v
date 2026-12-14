(** One quantifier bound for all occurrences and all selected formations in a
    given root receiver. The supplied table codes may be larger than their
    widths. Freshly allocated tables of width at most z also fit. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Schema.
From ManuscriptWholeRoot Require Writer.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptArithmeticDecoration Require Storage RuleStorage TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticExponentLaws.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation empty:=HeadFacts.empty.
Definition limit z R H K:=Add(ArithmeticFiniteSetActions.capacity(Succ z))(Add z(Add R(Add H K))).
Definition env_for e tags z R H K:=BoundedWalk.bind(limit z R H K)(BoundedWalk.bind tags e).
Definition registers (e:env) z R H K local t T x l(v:env) i:=nth i
 [nc 0;empty;t;T;x;l;Zero;empty;empty;v 2;v 4;v 0;v 1;v 3;v 5;z;R;z;H;z;K;Storage.ceiling(e 0);local] Zero.
Lemma room G z R H K:
 (le G(ArithmeticFiniteSetActions.capacity(Succ z))(limit z R H K)*le G z(limit z R H K)*
 le G R(limit z R H K)*le G H(limit z R H K)*le G K(limit z R H K))%type.
Proof.
 pose(a:=ArithmeticDigitBounds.extend_left G(ArithmeticFiniteSetActions.capacity(Succ z))(Add z(Add R(Add H K)))).
 pose(b:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G z(Add R(Add H K)))a).
 pose(c:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G R(Add H K))b).
 repeat split;first[apply ArithmeticAdditionCancellation.extend_right|
  exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)a)|
  exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)b)|
  exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)c)|
  exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G H K)c)].
Qed.
Lemma subject G W R c d D t T (tree:derives G(fact R(Succ W)Tree[c;tj d D t T])):le G t W.
Proof.
 eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 tree)].
 unfold tj,unary;cbn[nth].
 do 3(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
Qed.
Theorem fits G e tags z R H K c local t T x l v
 (tree:derives G(Writer.original e c t T))(wire:derives G(TagPackets.ready_formula(e 0)tags c x l))
 (chosen:derives G(Writer.selected e tags c T v))(source:le G(e 20)(e 0))(cap:le G(Storage.ceiling(e 0))z)
 (digit:le G local z):
 Schema.fit G(env_for e tags z R H K)(registers e z R H K local t T x l v).
Proof.
 destruct(room G z R H K)as [[[[fresh Z]raw]six]labels].
 pose(tagfit:=transitive _ _ _ _ cap Z).
 pose(W:=transitive _ _ _ _ (RuleStorage.carrier G(e 0))tagfit).
 pose(w:=transitive _ _ _ _ source W).
 destruct(CutCodomain.label_fields _ _ _ _ _ _ _ _ tree)as [[d D]ty].
 pose(tag:=and_left _ _ _ wire).
 pose(form:=and_left _ _ _ chosen). pose(formation:=and_left _ _ _ form).
 pose(rank:=and_left _ _ _(and_right _ _ _ form)).
 pose(cf:=and_left _ _ _(and_right _ _ _(and_right _ _ _ form))).
 pose(ht:=and_right _ _ _(and_right _ _ _ chosen)).
 intros i bound;do 23(destruct i as [|i];[first[
    exact Z|exact raw|exact six|exact labels|apply zero|exact tagfit|exact(transitive _ _ _ _ digit Z)|
    exact(transitive _ _ _ _ D w)|exact(transitive _ _ _ _ ty w)|exact(transitive _ _ _ _ (subject _ _ _ _ _ _ _ _ tree)w)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 formation)W)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 rank)W)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 rank)W)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tag)tagfit)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tag)tagfit)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 cf)tagfit)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 cf)tagfit)|
    exact(transitive _ _ _ _ ht(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 tree)w))]|]);lia.
Qed.
Print Assumptions fits.
