(** Deduce numeral equations for the actual arithmetic pairing syntax. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticEquality ArithmeticNumeralDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions.
From ManuscriptArithmeticEquations Require Import EquationProgram EquationRows AgreementBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.

Definition named J t v:=derives J (Eq t (numeral v)).
Definition named_pair J x y a b (X:named J x a) (Y:named J y b) : named J (pair_term x y) (pair a b).
Proof.
 unfold pair_term,pair,named. assert (P:named J (Add x y) (a+b)).
 { eapply transitivity;[apply addition; eassumption|apply ArithmeticNumeralDeductions.add]. }
 assert (Q:named J (Mul (Add x y) (Add x y)) ((a+b)*(a+b))).
 { eapply transitivity;[apply multiplication;exact P|apply ArithmeticNumeralDeductions.multiply]. }
 eapply transitivity;[apply addition;[|exact X]|apply ArithmeticNumeralDeductions.add].
 eapply transitivity;[apply addition;[apply eq_reflexivity|exact Q]|apply ArithmeticNumeralDeductions.add].
Defined.
Definition named_literal J c : named J (literal c) (ArithmeticTreeCodes.encode c).
Proof. induction c;[apply eq_reflexivity|apply named_pair;assumption]. Defined.
Definition fits J k t := {v:nat & (named J t v * (v<=tree_cap k))%type}.
Definition fit_num J k v (H:v<=tree_cap k) : fits J k (numeral v) :=
 existT _ v (eq_reflexivity _ _,H).
Definition fit_literal J k c (H:code_size c<=k) : fits J k (literal c) :=
 existT _ _ (named_literal J c,Nat.le_trans _ _ _ (tree_price c) (cap_mono _ _ H)).
Definition fit_pair J k x y (X:fits J k x) (Y:fits J k y) : fits J (S k) (pair_term x y).
Proof. destruct X as [a [A P]],Y as [b [B Q]];exists (pair a b);split;[apply named_pair|apply pair_cap];assumption. Defined.
Definition fit_weaken J i j t (I:i<=j) (X:fits J i t) : fits J j t.
Proof. destruct X as [v [V H]];exists v;split;[exact V|eapply Nat.le_trans;[exact H|apply cap_mono,I]]. Defined.
Definition fit_order J k t (X:fits J k t) : derives J (Le t (numeral (tree_cap k))).
Proof. destruct X as [v [V H]];eapply ArithmeticOrderDeductions.left_equality;
 [apply symmetry;exact V|apply ArithmeticNumeralDeductions.order,H]. Defined.

Definition ceiling k := numeral (tree_cap (10+k)).
Definition registers (xs:list term) i:=nth i xs Zero.
Definition quoted_term {n} (s:Syntax.Term nat n) := literal (encode_term s).
Fixpoint fittings J k xs : Type := match xs with
 | []=>unit | t::ts=>(fits J k t*fittings J k ts)%type end.
Definition register_fit J k xs : fittings J k xs -> forall i,fits J k (registers xs i).
Proof. induction xs as [|t ts IH];intros W [|i];try (apply (fit_num J k 0);lia).
 - exact (fst W).
 - exact (IH (snd W) i).
Defined.
Local Ltac field_fit k H :=
 first [apply fit_pair;[field_fit k H|field_fit k H]
       |eapply fit_weaken;[|apply H];lia
       |apply fit_num; eapply Nat.le_trans;[|apply cap_large];cbn;lia
       |apply (fit_num _ _ 0);lia].
Definition head_fit J k tag a (H:forall i,fits J k (a i)):
 fits J (10+k) (invoke (operation tag) (fields tag a)).
Proof.
 destruct tag;repeat match goal with p:parent |- _=>destruct p end;
 unfold invoke,binary,unary,atom;cbn [fields operation tuple_term parent_tag left_tag right_tag];
 unfold binary,unary,atom;cbn [tuple_term];change Zero with (numeral 0);field_fit k H.
Defined.

(** Both the equation-only table and the six-rule table install these
    exact clauses. The compiler needs just their introduction rules. *)
Definition writer J V R m H := forall tag a,
 (forall i,i<arity tag -> derives J (Le (a i) V)) ->
 derives J (rows H (Succ V) (child tag a)) ->
 derives J (rows R m (syntax tag a)) ->
 derives J (Le (invoke (operation tag) (fields tag a)) V) ->
 derives J (ArithmeticCheckerFacts.fact H (Succ V) (operation tag) (fields tag a)).
Definition equation_writer J V R m H (M:derives J (EquationProgram.model V R m H)) : writer J V R m H :=
 fun tag a => install J V R m H tag a M.
Definition write J k V R m H tag xs (room:derives J (Le (ceiling k) V))
 (install_row:writer J V R m H)
 (W:fittings J k xs)
 (C:derives J (rows H (Succ V) (child tag (registers xs))))
 (Sx:derives J (rows R m (syntax tag (registers xs)))) :
 derives J (ArithmeticCheckerFacts.fact H (Succ V) (operation tag) (fields tag (registers xs))).
Proof.
 eapply install_row;[|exact C|exact Sx|].
 - intros i _;eapply ArithmeticOrderDeductions.transitive;[|exact room];apply fit_order;eapply fit_weaken;[|apply register_fit,W];lia.
 - eapply ArithmeticOrderDeductions.transitive;[|exact room];apply fit_order,head_fit,register_fit,W.
Defined.
