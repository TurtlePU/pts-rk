(** Functionality of the complete recursive pass. The induction variable is
    the original full input code. Both operands of Link have already passed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallArguments
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticDomainDeductions ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows LinkFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation elem i xs := (nth i xs Zero).
Definition row V H s := ArithmeticBoundedQuantifierBlocks.alls 8 V
  (Imp (pass (ArithmeticClauseFormula.up 8 V) (ArithmeticClauseFormula.up 8 H)
       (Var 7) (ArithmeticClauseFormula.up 8 s) (Var 6) (Var 5) (Var 4) (Var 3))
  (Imp (pass (ArithmeticClauseFormula.up 8 V) (ArithmeticClauseFormula.up 8 H)
       (Var 7) (ArithmeticClauseFormula.up 8 s) (Var 6) (Var 2) (Var 1) (Var 0))
       (triple (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))).
Definition property V H := row (shift_term V) (shift_term H) (Var 0).
Definition prior V H s := ArithmeticInductionSyntax.before (property V H) s.

Lemma row_sub V H s f : subst_formula f (row V H s) =
  row (subst_term f V) (subst_term f H) (subst_term f s).
Proof. unfold row,pass,pass_args,triple;rewrite ArithmeticUniversalBlocks.block_subst.
  cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren V H s f : rename_formula f (row V H s) = row (rn f V) (rn f H) (rn f s).
Proof. unfold row,pass,pass_args,triple;rewrite ArithmeticBoundedClauseSyntax.all_block_rename.
  cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H s : inst s (property V H) = row V H s.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f : rename_formula (lift_rename f) (property V H)=property (rn f V) (rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H s f : rename_formula f (prior V H s) = prior (rn f V) (rn f H) (rn f s).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma bounded_row V H s : bounded (row V H s).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat apply bounded_imp;
 first [apply fact_bounded|unfold triple;repeat constructor]. Qed.

Lemma read_row G V H d s h x y c z w e (A:derives G(row V H s))
 (P:derives G(pass V H d s h x y c)) (Q:derives G(pass V H d s h z w e)):
 derives G(triple x y c z w e).
Proof.
  pose (a:=fun i=>nth i [e;w;z;c;y;x;h;d] Zero).
  assert (B:forall i,i<8->derives G(Le (a i) V)).
  { pose (field:=fun j (xs:list term) (K:derives G(fact H (Succ V) Tree xs))=>
      ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ xs j K)).
    intros [|[|[|[|[|[|[|[|i]]]]]]]] hi;try lia;
    first [exact (field 5 _ Q)|exact (field 4 _ Q)|exact (field 3 _ Q)|
      exact (field 5 _ P)|exact (field 4 _ P)|exact (field 3 _ P)|exact (field 2 _ P)|exact (field 0 _ P)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 8 G _ _ a B A) as F.
  unfold pass,pass_args,triple in F;cbn [subst_formula] in F;rewrite !fact_subst in F;
    cbn [map subst_term] in F;rewrite !ArithmeticLocalAssignments.assign_up in F.
  exact (imp_elim _ _ _ (imp_elim _ _ _ F P) Q).
Qed.
Definition change_inputs G V H d s h d' s' h' x y c (D:derives G(Eq d d'))
  (S:derives G(Eq s s')) (L:derives G(Eq h h')) (P:derives G(pass V H d s h x y c)):
  derives G(pass V H d' s' h' x y c).
Proof.
 eapply (ArithmeticCallArguments.facts_equal _ _ _ _ [d;s;h;x;y;c] [d';s';h';x;y;c]);
 [reflexivity|intros [|[|[|i]]] _;try assumption;destruct i as [|[|[|i]]];apply eq_reflexivity|exact P].
Qed.
Definition smaller G V H root d s h d' s' h' x y c z w e
 (IH:derives G(prior V H root)) (lt:derives G(Le (Succ s) root)) (D:derives G(Eq d d'))
 (S:derives G(Eq s s')) (L:derives G(Eq h h'))
 (P:derives G(pass V H d s h x y c)) (Q:derives G(pass V H d' s' h' z w e)):
 derives G(triple x y c z w e).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ _ IH lt) as A;rewrite at_term in A.
 eapply read_row;[exact A|exact P|eapply change_inputs;[apply symmetry,D|apply symmetry,S|apply symmetry,L|exact Q]].
Qed.
Definition input_pass G a k b l := matching G 3 (project a k) (project b l).
Definition output_pass G a k b l := same_output G 3 (project a k) (project b l).
Definition dormant k := match k with frozen _|mismatch _ _=>true|_=>false end.
Lemma dormant_shape k a (d:dormant k=true) :
 let xs:=project a k in elem 3 xs=elem 1 xs /\ elem 4 xs=elem 2 xs /\ elem 5 xs=Zero.
Proof. destruct k;try discriminate;repeat split;reflexivity. Qed.
Lemma dormant_clash G a k b q (ok:permitted k)(d:dormant k=true)(active:q=lambda \/ q=app)
 (S:derives G(Eq (elem 1 (project a k)) (form q (b 1) (b 2))))
 (H:derives G(Eq (elem 2 (project a k)) (form q (b 3) (b 4)))):derives G Bot.
Proof.
 destruct k as [p|p r| | | | | | | |];try discriminate.
 - apply (different G p q (a 1) (a 2) (b 1) (b 2));[destruct active as [->| ->];apply ok|exact S].
 - destruct (PassRows.same (frozen p) (frozen q)) as [E|E].
   + inversion E;subst;apply (different G r q (a 3) (a 4) (b 3) (b 4));[unfold permitted in ok;congruence|exact H].
   + apply (different G p q (a 1) (a 2) (b 1) (b 2));[congruence|exact S].
Qed.

Local Abbreviation children G V H k a := (outcome_rows G H (Succ V) (inner k a)).
Lemma body_agrees G V H root a b (IH:derives G(prior V H root)) (E:input_pass G a body_pass b body_pass)
 (src:derives G(Eq (elem 1 (project a body_pass)) root))
 (P:children G V H body_pass a)(Q:children G V H body_pass b) : output_pass G a body_pass b body_pass.
Proof.
 pose (data:=E 1 ltac:(lia));pose (labels:=E 2 ltac:(lia)).
 pose (body:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ data).
 pose (mark:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ labels).
 pose (lt:=ArithmeticOrderDeductions.right_equality _ _ _ _ src
    (ArithmeticBinaryConstructors.second_bound G TLam (a 1) (a 2))).
 pose (res:=smaller G V H root _ _ _ _ _ _ _ _ _ _ _ _ IH lt (E 0 ltac:(lia)) body mark
   (P 0 _ _ eq_refl) (Q 0 _ _ eq_refl)).
 intros [|[|[|i]]] h;try lia.
 - apply ArithmeticBinaryConstructors.binary_equal; [exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ data)|exact (and_left _ _ _ res)].
 - apply ArithmeticBinaryConstructors.binary_equal; [exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ labels)|exact (and_left _ _ _ (and_right _ _ _ res))].
 - exact (and_right _ _ _ (and_right _ _ _ res)).
Qed.
Lemma app_agrees G V W U H root a b (M:derives G(table V W U H))(R:derives G(model W U (Succ W)))
 (IH:derives G(prior V H root)) (E:input_pass G a children_pass b children_pass)
 (src:derives G(Eq (elem 1 (project a children_pass)) root))
 (P:children G V H children_pass a)(Q:children G V H children_pass b) : output_pass G a children_pass b children_pass.
Proof.
 pose (data:=E 1 ltac:(lia));pose (labels:=E 2 ltac:(lia)).
 pose (left:=smaller G V H root _ _ _ _ _ _ _ _ _ _ _ _ IH
   (ArithmeticOrderDeductions.right_equality _ _ _ _ src (ArithmeticBinaryConstructors.first_bound G TApp (a 1) (a 2)))
   (E 0 ltac:(lia)) (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ data)
   (ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ labels) (P 0 _ _ eq_refl) (Q 0 _ _ eq_refl)).
 pose (right:=smaller G V H root _ _ _ _ _ _ _ _ _ _ _ _ IH
   (ArithmeticOrderDeductions.right_equality _ _ _ _ src (ArithmeticBinaryConstructors.second_bound G TApp (a 1) (a 2)))
   (E 0 ltac:(lia)) (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ data)
   (ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ labels) (P 1 _ _ eq_refl) (Q 1 _ _ eq_refl)).
 pose (pre:=fun p=>[p 0;p 5;p 6;p 8;p 9;p 11;p 12;p 13] : list term).
 pose (ys:=[a 0;a 5;a 6;a 8;a 9;b 11;b 12;b 13]).
 assert (change:derives G(fact H (Succ V) Children ys)).
 { eapply (ArithmeticCallArguments.facts_equal _ _ _ _ (pre b) ys); [reflexivity| |exact (Q 2 _ _ eq_refl)].
   intros [|[|[|[|[|[|[|[|i]]]]]]]] h;try lia;try apply eq_reflexivity;apply symmetry;
   first [exact (E 0 ltac:(lia))|exact (and_left _ _ _ left)|exact (and_left _ _ _ right)|
          exact (and_left _ _ _ (and_right _ _ _ left))|exact (and_left _ _ _ (and_right _ _ _ right))]. }
 pose (res:=link_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M R (P 2 _ _ eq_refl) change).
 intros [|[|[|i]]] h;try lia;[exact (and_left _ _ _ res)|exact (and_left _ _ _ (and_right _ _ _ res))|].
 apply ArithmeticEquality.addition;[exact (and_right _ _ _ (and_right _ _ _ res))|].
 apply ArithmeticEquality.addition;[exact (and_right _ _ _ (and_right _ _ _ right))|exact (and_right _ _ _ (and_right _ _ _ left))].
Qed.
Lemma active_kind k (T:operation k=Tree) (D:dormant k=false) : {k=body_pass}+{k=children_pass}.
Proof. destruct k;try discriminate;[left|right];reflexivity. Qed.
Lemma active_clash G a k b l (T:operation l=Tree)(D:dormant l=false)(ok:valid k)(Z:dormant k=true)
 (E:input_pass G a k b l) : derives G Bot.
Proof.
 destruct (active_kind l T D) as [->| ->].
 - eapply (dormant_clash G a k b lambda (valid_permitted _ ok) Z (or_introl eq_refl));[exact (E 1 ltac:(lia))|exact(E 2 ltac:(lia))].
 - eapply (dormant_clash G a k b app (valid_permitted _ ok) Z (or_intror eq_refl));[exact (E 1 ltac:(lia))|exact(E 2 ltac:(lia))].
Qed.
Lemma unique_step G V W U H d s h x y c z w e (M:derives G(table V W U H))
 (R:derives G(model W U (Succ W))) (IH:derives G(prior V H s))
 (P:derives G(pass V H d s h x y c)) (Q:derives G(pass V H d s h z w e)):
 derives G(triple x y c z w e).
Proof.
 eapply (unify_rows _ _ _ _ _ Tree [d;s;h] _ _ _ _ _ _ M P Q).
 intros k l ok ol K L J f a b move F E C D I I' O O'.
 pose proof (move _ IH) as prior0;rewrite prior_ren in prior0.
 destruct (dormant k) eqn:Z, (dormant l) eqn:Z'.
 - destruct (dormant_shape _ a Z) as [A [B N]],(dormant_shape _ b Z') as [A' [B' N']].
   intros [|[|[|i]]] hi;try lia;cbn [length Nat.add].
   + change (derives J (Eq (elem 3 (project a k)) (elem 3 (project b l))));rewrite A,A';apply E;cbn;lia.
   + change (derives J (Eq (elem 4 (project a k)) (elem 4 (project b l))));rewrite B,B';apply E;cbn;lia.
   + change (derives J (Eq (elem 5 (project a k)) (elem 5 (project b l))));rewrite N,N';apply eq_reflexivity.
 - intros i _;apply false_elim;exact (active_clash _ _ _ _ _ L Z' ok Z E).
 - intros i _;apply false_elim;exact (active_clash _ _ _ _ _ K Z ol Z' (exchange _ _ _ _ E)).
 - destruct (active_kind _ K Z) as [->| ->], (active_kind _ L Z') as [->| ->].
   + exact (body_agrees _ _ _ _ _ _ prior0 E (F 1) I I').
   + intros i _;apply false_elim. exact (different J lambda app (a 1) (a 2) (b 1) (b 2) ltac:(discriminate) (E 1 ltac:(cbn;lia))).
   + intros i _;apply false_elim. exact (different J app lambda (a 1) (a 2) (b 1) (b 2) ltac:(discriminate) (E 1 ltac:(cbn;lia))).
   + pose proof(move _ M) as MM;rewrite table_ren in MM. pose proof(move _ R) as RR;rewrite model_rename in RR.
     exact (app_agrees _ _ _ _ _ _ _ _ MM RR prior0 E (F 1) I I').
Qed.

Lemma row_step G V W U H s (M:derives G(table V W U H)) (R:derives G(model W U (Succ W)))
 (I:derives G(prior V H s)) : derives G(row V H s).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V _ _ M) as m; unfold ArithmeticQuantifierBlocks.raise in m;rewrite table_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V _ _ R) as r; unfold ArithmeticQuantifierBlocks.raise in r;rewrite model_rename in r.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V _ _ I) as i; unfold ArithmeticQuantifierBlocks.raise in i;rewrite prior_ren in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply unique_step;[do 2 apply under;exact m|do 2 apply under;exact r|do 2 apply under;exact i|apply under,here|apply here].
Qed.
Theorem all_unique G V W U H (M:derives G(table V W U H)) (R:derives G(model W U (Succ W))):
 derives G(All (property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values; [apply bounded_row|].
 pose proof(renaming _ _ S M) as m;rewrite table_ren in m.
 pose proof(renaming _ _ S R) as r;rewrite model_rename in r.
 apply all_intro,imp_intro. eapply row_step;[apply under;exact m|apply under;exact r|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem pass_unique G V W U H d s h x y c z w e (M:derives G(table V W U H)) (R:derives G(model W U (Succ W)))
 (P:derives G(pass V H d s h x y c)) (Q:derives G(pass V H d s h z w e)):
 derives G(triple x y c z w e).
Proof. pose proof(all_elim _ _ s (all_unique _ _ _ _ _ M R)) as A;rewrite at_term in A;eapply read_row;[exact A|exact P|exact Q]. Qed.
Definition sentence := ArithmeticQuantifierBlocks.alls 4
 (Imp (table (Var 3) (Var 2) (Var 1) (Var 0))
  (Imp (model (Var 2) (Var 1) (Succ (Var 2))) (All (property (Var 3) (Var 0))))).
Theorem uniform : derives [] sentence.
Proof. do 4 apply all_intro;do 2 apply imp_intro;eapply all_unique;[apply under,here|apply here]. Qed.
