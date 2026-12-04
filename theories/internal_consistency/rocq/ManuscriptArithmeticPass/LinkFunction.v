(** The post-child decision is functional on all original-model rows.
    The two overlapping Maximum clauses are handled by maximum_unique. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSubstitutionFunctionality ArithmeticMaximumFunctionality ArithmeticNaturalFunctionality
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSourceModelWitnesses ArithmeticCallArguments ArithmeticPairDeductions StructuralCodes ArithmeticTreeCodes ArithmeticSuccessorDeductions.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation elem i xs := (nth i xs Zero).
Definition matching G n xs ys := forall i,i<n -> derives G (Eq (elem i xs) (elem i ys)).
Definition same_output G n xs ys := forall i,i<3 ->
  derives G (Eq (elem (n+i) xs) (elem (n+i) ys)).
Definition exchange G n xs ys (E:matching G n xs ys):matching G n ys xs :=
 fun i v=>symmetry _ _ _ (E i v).
Lemma grade_parts G p q r s (E:derives G(Eq (SubjectTags.grades p q) (SubjectTags.grades r s))) :
  derives G(And (Eq p r) (Eq q s)).
Proof.
  apply and_intro; apply (ArithmeticTreeDeductions.unary_injective _ TSort);
    [exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ E)|
     exact (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ E)].
Qed.
Local Abbreviation ext G W U k a := (outcome_rows G U (Succ W) (original k a)).
Local Abbreviation inp G a k b l := (matching G 5 (project a k) (project b l)).
Local Abbreviation out G a k b l := (same_output G 5 (project a k) (project b l)).

Definition rank_agrees G W U a b k l (M:derives G (model W U (Succ W)))
 (same:inp G a (compare k) b (compare l)) (P:ext G W U (compare k) a) (Q:ext G W U (compare l) b) :
 derives G (Eq (a 10) (b 10)).
Proof.
 assert (labels:derives G(Eq (binary TLam (SubjectTags.grades (a 3)(a 4)) (a 5))
                              (binary TLam (SubjectTags.grades (b 3)(b 4)) (b 5))))
   by (destruct k,l;exact (same 2 ltac:(lia))).
 pose (tags:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ labels).
 pose (fields:=grade_parts _ _ _ _ _ tags).
 assert (dec:forall ca cb va vb, derives G(Eq ca cb)-> derives G(fact U (Succ W) Natural [ca;va])->
       derives G(fact U (Succ W) Natural [cb;vb])->derives G(Eq va vb)).
 { intros ca cb va vb e h j; eapply ArithmeticNaturalFunctionality.natural_unique; [exact M| |exact j].
   eapply two_equal; [exact e|apply eq_reflexivity|exact h]. }
 assert (A:derives G(Eq (a 8) (b 8))).
 { eapply dec;[exact (and_left _ _ _ fields)|apply (P 0);destruct k;reflexivity|apply (Q 0);destruct l;reflexivity]. }
 assert (B:derives G(Eq (a 9) (b 9))).
 { eapply dec;[exact (and_right _ _ _ fields)|apply (P 1);destruct k;reflexivity|apply (Q 1);destruct l;reflexivity]. }
 eapply ArithmeticMaximumFunctionality.maximum_unique;[exact M| |apply (Q 2);destruct l;reflexivity].
 eapply (ArithmeticCallArguments.three_equal _ _ _ _ (Succ (a 8)) (a 9) (a 10));
 [apply successor,A|exact B|apply eq_reflexivity|apply (P 2);destruct k;reflexivity].
Qed.
Definition fire_pair G W U a b (M:derives G (model W U (Succ W)))
 (same:inp G a (compare hit) b (compare hit)) (P:ext G W U (compare hit) a) (Q:ext G W U (compare hit) b):
 out G a (compare hit) b (compare hit).
Proof.
 assert (align:forall s t u v x y, derives G(Eq s t)->derives G(Eq u v)->
    derives G(fact U (Succ W) Substitute [Zero;s;u;x])->
    derives G(fact U (Succ W) Substitute [Zero;t;v;y])->derives G(Eq x y)).
 { intros s t u v x y e h px py. eapply ArithmeticSubstitutionFunctionality.substitution_unique; [exact M| |exact py].
   eapply (ArithmeticCallArguments.facts_equal _ _ _ _ [Zero;s;u;x] [Zero;t;v;x]);
     [reflexivity|intros [|[|[|[|i]]]] h';try apply eq_reflexivity; assumption|exact px]. }
 intros [|[|[|i]]] lim; try lia.
 - eapply align;[exact (same 3 ltac:(lia))|apply (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (same 1 ltac:(lia)))|
     apply (P 3);reflexivity|apply (Q 3);reflexivity].
 - eapply align;[exact (same 4 ltac:(lia))|apply (ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (same 2 ltac:(lia)))|
     apply (P 4);reflexivity|apply (Q 4);reflexivity].
 - apply eq_reflexivity.
Qed.

Definition permitted k : Prop := match k with
 | frozen q=>q<>lambda /\ q<>app | mismatch p q=>p<>q | rigid q|unmarked q=>q<>lambda
 | bad_tag q=>q<>app | bad_left q|bad_right q=>q<>universe | _=>True end.
Lemma valid_permitted k : valid k -> permitted k.
Proof.
  unfold valid; generalize k; clear k; 
  assert (H:Forall permitted instructions) by (repeat constructor; discriminate).
  intros k I; apply (proj1 (Forall_forall _ _) H),I.
Qed.
Definition different G p q x y z w (neq:p<>q)
 (E:derives G(Eq (form p x y) (form q z w))) : derives G Bot.
Proof. destruct p,q; try contradiction.
 all: eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate.
Qed.
Definition no_fire G W U a b k (M:derives G(model W U (Succ W))) (L:operation k=Children)
 (ok:permitted k) (skip:k<>compare hit) (same:inp G a k b (compare hit))
 (P:ext G W U k a) (Q:ext G W U (compare hit) b)
 (C:derives G(condition k a)) (D:derives G(condition (compare hit) b)) : derives G Bot.
Proof.
 destruct k as [q|p q| | |q|q|q|q|q|choice]; try discriminate.
 - exact (different G q lambda _ _ _ _ ok (same 1 ltac:(lia))).
 - exact (different G q lambda _ _ _ _ ok (same 2 ltac:(lia))).
 - pose (tag:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia))).
   exact (different G q app _ _ _ _ ok tag).
 - pose (tag:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia))).
   pose (x:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ tag).
   exact (different G q universe _ _ _ Zero ok x).
 - pose (tag:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia))).
   pose (y:=ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ tag).
   exact (different G q universe _ _ _ Zero ok y).
 - pose (r:=rank_agrees G W U a b choice hit M same P Q).
   assert (deg:derives G(Eq (a 0) (b 0))) by (destruct choice;exact (same 0 ltac:(lia))).
   pose (e:=transitivity _ _ _ _ (transitivity _ _ _ _ r D) (symmetry _ _ _ deg)).
   destruct choice; [|contradiction|].
   + eapply imp_elim; [apply ArithmeticDiscreteOrder.successor_impossible|].
     eapply ArithmeticOrderDeductions.right_equality; [apply symmetry;exact e|exact C].
   + eapply imp_elim; [apply ArithmeticDiscreteOrder.successor_impossible|].
     eapply ArithmeticOrderDeductions.right_equality; [exact e|exact C].
Qed.
Definition kept k := match k with compare hit=>false|_=>true end.
Lemma kept_character k a : operation k = Children -> kept k=true ->
 let xs:=project a k in elem 5 xs=binary TApp (elem 1 xs) (elem 3 xs) /\
 elem 6 xs=binary TApp (elem 2 xs) (elem 4 xs) /\ elem 7 xs=Zero.
Proof. destruct k;try discriminate;try (destruct k);intros;try discriminate;repeat split;reflexivity. Qed.
Definition local_unique G W U a k b l (M:derives G(model W U (Succ W)))
 (K:operation k=Children)(L:operation l=Children)(ok:valid k)(ol:valid l)
 (same:inp G a k b l)(P:ext G W U k a)(Q:ext G W U l b)
 (C:derives G(condition k a))(D:derives G(condition l b)):out G a k b l.
Proof.
 destruct (PassRows.same k (compare hit)) as [->|nk];
 destruct (PassRows.same l (compare hit)) as [->|nl].
 - exact (fire_pair _ _ _ _ _ M same P Q).
 - intros i _;apply false_elim. exact (no_fire _ _ _ _ _ l M L (valid_permitted _ ol) nl (exchange _ _ _ _ same) Q P D C).
 - intros i _;apply false_elim. exact (no_fire _ _ _ _ _ k M K (valid_permitted _ ok) nk same P Q C D).
 - assert (keep:forall j,j<>compare hit -> kept j=true) by (intros j neq;destruct j as [| | | | | | | | |v];try reflexivity;destruct v;try reflexivity;exfalso;apply neq;reflexivity).
   destruct (kept_character k a K (keep k nk)) as [x [y z]].
   destruct (kept_character l b L (keep l nl)) as [x' [y' z']].
   intros [|[|[|i]]] h; try lia.
   + change (derives G(Eq (elem 5 (project a k)) (elem 5 (project b l))));rewrite x,x'.
     apply ArithmeticBinaryConstructors.binary_equal;apply same;lia.
   + change (derives G(Eq (elem 6 (project a k)) (elem 6 (project b l))));rewrite y,y'.
     apply ArithmeticBinaryConstructors.binary_equal;apply same;lia.
   + change (derives G(Eq (elem 7 (project a k)) (elem 7 (project b l))));rewrite z,z';apply eq_reflexivity.
Qed.

Definition triple x y c z w e := And (Eq x z) (And (Eq y w) (Eq c e)).
Lemma unify_rows G V W U H op pre x y c z w e
 (M:derives G(table V W U H))
 (X:derives G(fact H (Succ V) op (pre++[x;y;c])))
 (Y:derives G(fact H (Succ V) op (pre++[z;w;e])))
 (local:forall k l, valid k->valid l->operation k=op->operation l=op->
   forall J f a b,ArithmeticSourceModelWitnesses.extends G J f->
   (forall i,derives J(Eq (elem i (project a k)) (rename_term f (elem i (pre++[x;y;c])))))->
   matching J (length pre) (project a k) (project b l)->
   derives J(condition k a)->derives J(condition l b)->
   outcome_rows J (rename_term f H) (Succ (rename_term f V)) (inner k a)->
   outcome_rows J (rename_term f H) (Succ (rename_term f V)) (inner l b)->
   outcome_rows J (rename_term f U) (Succ (rename_term f W)) (original k a)->
   outcome_rows J (rename_term f U) (Succ (rename_term f W)) (original l b)->
   same_output J (length pre) (project a k) (project b l)) :
 derives G (triple x y c z w e).
Proof.
 eapply (inspect_pair _ _ _ _ _ _ _ _ _ M X Y).
 intros k l ok ol K L J f a b m E F C D I I' O O'.
 assert (args:matching J (length pre) (project a k) (project b l)).
 { intros i hi. pose proof (E i) as A;pose proof(F i) as B;rewrite app_nth1 in A,B by exact hi.
   exact (transitivity _ _ _ _ A (symmetry _ _ _ B)). }
 pose (answer:=local k l ok ol K L J f a b m E args C D I I' O O').
 assert (at_out:forall i,i<3->derives J(Eq (rename_term f (elem i [x;y;c])) (rename_term f (elem i [z;w;e])))).
 { intros i hi. pose proof(E (length pre+i)) as A;pose proof(F (length pre+i)) as B.
   rewrite app_nth2_plus in A,B. exact (transitivity _ _ _ _ (symmetry _ _ _ A)
       (transitivity _ _ _ _ (answer i hi) B)). }
 apply and_intro;[exact(at_out 0 ltac:(lia))|apply and_intro;[exact(at_out 1 ltac:(lia))|exact(at_out 2 ltac:(lia))]].
Qed.
Theorem link_unique G V W U H d s h u v x y c z w e
 (M:derives G(table V W U H)) (raw:derives G(model W U (Succ W)))
 (P:derives G(link V H d s h u v x y c)) (Q:derives G(link V H d s h u v z w e)):
 derives G(triple x y c z w e).
Proof.
 eapply (unify_rows _ _ _ _ _ Children [d;s;h;u;v] _ _ _ _ _ _ M P Q).
 intros k l ok ol K L J f a b m _ E C D _ _ O O'.
 pose proof (m _ raw) as R; rewrite model_rename in R.
 exact (local_unique J _ _ _ _ _ _ R K L ok ol E O O' C D).
Qed.
