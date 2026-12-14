(** Both directions of the numerical budget. A list has one extra pair layer
    at the same mass: the last cons can have the full mass of its element. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export RowInduction.
From PTSrk.SelfConsistency Require Export ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticQuoteSlack ArithmeticExponentLaws ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds
 ArithmeticNumeralDeductions ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Local Abbreviation lft:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation rgt:=ArithmeticDigitBounds.extend_left.
Local Abbreviation mono:=ArithmeticAdditionOrder.monotone.
Definition base p:=Exp(ArithmeticNumericEnvelopes.ambient p).
Definition exp_bound (tree:bool) p:=if tree then base p else next(base p).
Definition paid tree p q:=envelope(exp_bound tree p)q.
Definition code_limit tree p:=Exp(exp_bound tree p).
Definition floor (tree:bool):=if tree then Succ Zero else Zero.
Definition scale p d:=Add p(Succ d).
Definition upper p d:=Mul(scale p d)(Succ d).
Definition formed tree q p:=And(Le(floor tree)p)(And(Le p(Succ q))(paid tree p q)).
Definition funded tree q d p k:=And(formed tree q p)(And(Le p k)(And(Le k(upper p d))(paid tree k d))).
Lemma ceiling G tree p q (P:derives G(paid tree p q)):derives G(Le q(code_limit tree p)).
Proof. eapply transitive;[apply lft|exact P]. Qed.
Lemma base_mono G p r (E:derives G(Le p r)):derives G(Le(base p)(base r)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,E. Qed.
Lemma rise G p r (gt:derives G(Le(Succ p)r)):derives G(Le(level 3(base p))(base r)).
Proof. eapply transitive;[apply ArithmeticQuoteSlack.three_layers|apply ArithmeticExponentLaws.monotone,ArithmeticQuoteSlack.ambient_six_gap,gt]. Qed.
Lemma layer_rise G p r n (N:n<=3)(gt:derives G(Le(Succ p)r)):derives G(Le(level n(base p))(base r)).
Proof. eapply transitive;[|apply rise,gt];destruct n as [|[|[|[|n]]]];try lia;cbn [level];repeat first[apply reflexive|eapply transitive;[|apply next_increases]].
Qed.
Lemma literal_paid G b p tag:derives G(paid b p(atom tag)).
Proof. apply ArithmeticQuoteSlack.literal;[pose proof(tag_bound tag);lia|]. destruct b;[apply ArithmeticQuoteSlack.base_small|].
 eapply transitive;[apply ArithmeticQuoteSlack.base_small|apply next_increases]. Qed.
Lemma positive_sum G p x (P:derives G(Le(Succ Zero)p)):derives G(Le(Succ x)(Add p x)).
Proof. eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionOrder.right_monotone,P]. Qed.
Lemma arrow_paid G xs q x p (X:derives G(paid false x xs))(P:derives G(paid true p q)):
 derives G(paid true (mass_arrow x p)(pair_term xs q)).
Proof. eapply enlarge;[apply (layer_rise _ (Add x p) _ 2 ltac:(lia)),reflexive|].
 apply pair_envelope.
 - eapply enlarge;[apply next_monotone,base_mono,lft|exact X].
 - eapply enlarge;[eapply transitive;[apply base_mono,rgt|apply next_increases]|exact P].
Qed.
Lemma cons_paid G q qs p x (nz:derives G(Le(Succ Zero)p))
 (Q:derives G(paid true p q))(D:derives G(paid false x qs)):derives G(paid false (Add p x)(pair_term q qs)).
Proof. apply pair_envelope.
 - eapply enlarge;[apply base_mono,lft|exact Q].
 - eapply enlarge;[apply(layer_rise _ x _ 1 ltac:(lia)),positive_sum,nz|exact D].
Qed.
Lemma gap G x y:derives G(Le(Succ(Succ(Succ(Add x y))))(pair_term x y)).
Proof.
 unfold pair_term;eapply transitive;[|apply lft].
 eapply transitive;[|apply mono;[apply ArithmeticNumeralDeductions.order;exact(ltac:(lia):3<=32)|apply ArithmeticPairDeductions.square_lower]].
 apply left_equality with (s:=Add(numeral 3)(Add x y));[|apply reflexive].
 do 3 (eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor]);apply ArithmeticAdditionOrder.left_zero.
Qed.
Lemma sum_succ G a b:derives G(Eq(Add(Succ a)(Succ b))(Succ(Succ(Add a b)))).
Proof. eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,arithmetic,addition_successor]. Qed.
Lemma pair_mass G q xs p x (P:derives G(Le p(Succ q)))(X:derives G(Le x(Succ xs))):
 derives G(Le(Succ(Add p x))(pair_term q xs)).
Proof. eapply transitive;[apply successor_monotone,mono;[exact P|exact X]|].
 eapply left_equality;[apply symmetry,successor,sum_succ|apply gap]. Qed.
Lemma form_ground G:derives G(formed true (atom NZero)(Succ Zero)).
Proof. apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|apply literal_paid]]. Qed.
Lemma form_empty G:derives G(formed false (atom GEmpty) Zero).
Proof. apply and_intro;[apply zero|apply and_intro;[apply zero|apply literal_paid]]. Qed.
Lemma form_arrow G xs q x p (X:derives G(formed false xs x))(P:derives G(formed true q p)):
 derives G(formed true (pair_term xs q)(mass_arrow x p)).
Proof. apply and_intro;[apply successor_monotone,zero|apply and_intro].
 - eapply transitive;[apply pair_mass;[exact(and_left _ _ _(and_right _ _ _ X))|exact(and_left _ _ _(and_right _ _ _ P))]|apply successor_right,reflexive].
 - apply arrow_paid;[exact(and_right _ _ _(and_right _ _ _ X))|exact(and_right _ _ _(and_right _ _ _ P))].
Qed.
Lemma form_cons G q xs p x (P:derives G(formed true q p))(X:derives G(formed false xs x)):
 derives G(formed false (pair_term q xs)(Add p x)).
Proof. apply and_intro;[apply zero|apply and_intro].
 - apply successor_right,ArithmeticCallBounds.forget_successor,pair_mass;
   [exact(and_left _ _ _(and_right _ _ _ P))|exact(and_left _ _ _(and_right _ _ _ X))].
 - apply cons_paid;[exact(and_left _ _ _ P)|exact(and_right _ _ _(and_right _ _ _ P))|exact(and_right _ _ _(and_right _ _ _ X))].
Qed.
Lemma scale_leaf G p d:derives G(Le p(upper p d)).
Proof. eapply transitive;[apply lft|]. eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticDigitBounds.product_lower,successor_monotone,zero. Qed.
Lemma scale_child G p d h e B (L:derives G(Le(scale p d)B))(H:derives G(Le h(upper p d)))
 (D:derives G(Le(Succ d)e)):derives G(Le h (Mul B e)).
Proof. eapply transitive;[exact H|apply ArithmeticProductComparison.monotone;assumption]. Qed.
Lemma add_cost G B x y h j (X:derives G(Le h(Mul B x)))(Y:derives G(Le j(Mul B y))):
 derives G(Le(Add h j)(Mul B(Add x y))).
Proof. eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|apply mono;assumption]. Qed.
Lemma overhead G B p d h (P:derives G(Le p B))(H:derives G(Le h(Mul B d))):
 derives G(Le(Add p h)(Mul B(Succ d))).
Proof. eapply right_equality;[apply symmetry,arithmetic,multiplication_successor|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|apply mono;assumption]. Qed.
Lemma app_scales G xs x p df ds (X:derives G(Le x(Succ xs))):
 let d:=pair_term xs(pair_term df ds) in
 (derives G(Le(scale(mass_arrow x p)df)(scale p d)) *
  derives G(Le(scale x ds)(scale p d)) *
  derives G(Le(Add(Succ df)(Succ ds))d))%type.
Proof.
 intro d.
 assert(first:derives G(Le(Succ(Succ(Add xs df)))d)).
 { eapply transitive;[|apply ArithmeticCallBounds.forget_successor,gap].
   do 2 apply successor_monotone;apply ArithmeticAdditionOrder.right_monotone,
    ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound. }
 assert(second:derives G(Le(Succ(Succ(Add xs ds)))d)).
 { eapply transitive;[|apply ArithmeticCallBounds.forget_successor,gap].
   do 2 apply successor_monotone;apply ArithmeticAdditionOrder.right_monotone,
    ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. }
 split;[split|].
 - unfold scale,mass_arrow;eapply left_equality;[apply symmetry,sum_succ|].
   assert(swap:derives G(Eq(Add(Add x p)df)(Add p(Add x df)))).
   { eapply ArithmeticEquality.transitivity;[apply addition_left,ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionAssociativity.associative]. }
   eapply left_equality;[apply symmetry,successor,successor;exact swap|].
   eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,arithmetic,addition_successor]|].
   apply ArithmeticAdditionOrder.right_monotone,successor_monotone.
   eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.left_monotone,X|].
   eapply left_equality;[apply symmetry,successor,left_successor|exact first].
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,X|].
   eapply left_equality;[apply symmetry,sum_succ|].
   eapply transitive;[exact second|eapply transitive;[apply successor_right,reflexive|apply rgt]].
 - eapply left_equality;[apply symmetry,sum_succ|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,gap|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma weight_sort G:derives G(funded true(atom NZero)(atom CSort)(Succ Zero)(Succ Zero)).
Proof. apply and_intro;[apply form_ground|apply and_intro;[apply reflexive|apply and_intro;[apply scale_leaf|apply literal_paid]]]. Qed.
Lemma weight_var G q p (P:derives G(formed true q p)):derives G(funded true q(atom CVar)p p).
Proof. apply and_intro;[exact P|apply and_intro;[apply reflexive|apply and_intro;[apply scale_leaf|apply literal_paid]]]. Qed.
Lemma weight_nil G:derives G(funded false(atom GEmpty)(atom GEmpty)Zero Zero).
Proof. apply and_intro;[apply form_empty|apply and_intro;[apply zero|apply and_intro;[apply zero|apply literal_paid]]]. Qed.
Lemma weight_lam G xs q d x p h (X:derives G(formed false xs x))(F:derives G(funded true q d p h)):
 derives G(funded true(pair_term xs q)(unary CAbstraction d)(mass_arrow x p)(Add(mass_arrow x p)h)).
Proof.
 pose (r:=mass_arrow x p);pose (w:=unary CAbstraction d).
 pose proof(form_arrow _ _ _ _ _ X (and_left _ _ _ F)) as Q.
 apply and_intro;[exact Q|apply and_intro;[apply lft|apply and_intro]].
 - apply overhead;[apply lft|]. eapply scale_child;[|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))|apply ArithmeticPairDeductions.right_bound].
   apply mono;[apply successor_right,rgt|apply successor_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply enlarge;[apply(layer_rise _ h _ 1 ltac:(lia)),positive_sum;exact(and_left _ _ _ Q)|].
   apply pair_envelope;[exact(literal_paid G true h CAbstraction)|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ F)))].
Qed.
Lemma weight_cons G q xs d ds p x h j (F:derives G(funded true q d p h))(D:derives G(funded false xs ds x j)):
 derives G(funded false(pair_term q xs)(pair_term d ds)(Add p x)(Add h j)).
Proof.
 pose proof(and_right _ _ _ F) as f;pose proof(and_right _ _ _ D) as a.
 apply and_intro;[apply form_cons;exact(and_left _ _ _ F)||exact(and_left _ _ _ D)|].
 apply and_intro;[apply mono;[exact(and_left _ _ _ f)|exact(and_left _ _ _ a)]|apply and_intro].
 - eapply transitive;[apply add_cost|apply ArithmeticMultiplicationOrder.right_monotone];[| |].
   + eapply scale_child;[apply mono;[apply lft|apply successor_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|exact(and_left _ _ _(and_right _ _ _ f))|apply reflexive].
   + eapply scale_child;[apply mono;[apply rgt|apply successor_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|exact(and_left _ _ _(and_right _ _ _ a))|apply reflexive].
   + eapply left_equality;[apply symmetry,sum_succ|]. apply successor_right,ArithmeticCallBounds.forget_successor,gap.
 - apply cons_paid;[eapply transitive;[exact(and_left _ _ _(and_left _ _ _ F))|exact(and_left _ _ _ f)]|
   exact(and_right _ _ _(and_right _ _ _ f))|exact(and_right _ _ _(and_right _ _ _ a))].
Qed.
Lemma weight_app G q xs df ds p x h j (Q:derives G(formed true q p))
 (F:derives G(funded true(pair_term xs q)df(mass_arrow x p)h))
 (D:derives G(funded false xs ds x j)):
 derives G(funded true q(pair_term xs(pair_term df ds))p(cost_app p h j)).
Proof.
 pose proof(and_left _ _ _ F) as formf;pose proof(and_right _ _ _ F) as f;pose proof(and_right _ _ _ D) as a.
 destruct(app_scales G xs x p df ds (and_left _ _ _(and_right _ _ _(and_left _ _ _ D)))) as [[Lf La] parts].
 apply and_intro;[exact Q|apply and_intro;[apply lft|apply and_intro]].
 - apply overhead;[apply lft|]. eapply transitive;[apply add_cost|apply ArithmeticMultiplicationOrder.right_monotone,parts].
   + eapply scale_child;[exact Lf|exact(and_left _ _ _(and_right _ _ _ f))|apply reflexive].
   + eapply scale_child;[exact La|exact(and_left _ _ _(and_right _ _ _ a))|apply reflexive].
 - eapply enlarge;[apply(layer_rise _ (Add h j) _ 3 ltac:(lia)),positive_sum;exact(and_left _ _ _ Q)|].
   apply pair_envelope.
   + eapply enlarge;[eapply transitive;[|apply (level_increases 2)];apply base_mono;eapply transitive;[exact(and_left _ _ _ f)|apply lft]|].
     unfold envelope;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact(and_right _ _ _(and_right _ _ _ formf))].
   + apply pair_envelope.
     * eapply enlarge;[eapply transitive;[apply base_mono,lft|apply next_increases]|exact(and_right _ _ _(and_right _ _ _ f))].
     * eapply enlarge;[apply next_monotone,base_mono,rgt|exact(and_right _ _ _(and_right _ _ _ a))].
Qed.
