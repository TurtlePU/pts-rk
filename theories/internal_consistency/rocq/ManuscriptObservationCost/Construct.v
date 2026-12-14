(** Every register in a cost clause occurs in a checked child row. Paying
    the new head therefore suffices for finite-table insertion. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Definition term_eq_dec (s t:term):{s=t}+{s<>t}. Proof. decide equality;apply PeanoNat.Nat.eq_dec. Defined.

Definition arity i:=match i with ground|empty|sort_leaf|no_args=>0|var_leaf=>2|arrow|cons=>4|lambda=>6|application|more_args=>8 end.
Lemma write G U K i a (M:derives G(CostProgram.model U K))
 (C:facts G U K(children i a))(pay:raw_fit G U(request(output i a))):derives G(ask K U(output i a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (CostProgram.clause i)(slot i) U Zero Zero K(Succ U)a);
 [destruct i;reflexivity|exact M| |destruct i;apply eq_reflexivity|destruct i;apply eq_reflexivity|
 pose proof(CostProgram.values _ _ _ _ C) as F;destruct i;exact F|destruct i;apply eq_reflexivity|
 apply ArithmeticSuccessorDeductions.successor_monotone,pay].
 replace (ArithmeticClauseFormula.local_count(ArithmeticRelativeHornSyntax.body(CostProgram.clause i))) with (arity i)
   by (destruct i;vm_compute;reflexivity).
 destruct i;cbn [children facts arity] in *;repeat match goal with h:(_*_)%type|-_=>destruct h end;
 intros [|[|[|[|[|[|[|[|j]]]]]]]] L;try lia;
 match goal with h:derives _ _|-_=>first[exact(within _ _ _ _ _ 0 h)|exact(within _ _ _ _ _ 1 h)|
 exact(within _ _ _ _ _ 2 h)|exact(within _ _ _ _ _ 3 h)] end.
Qed.
Definition meaning (v:query) :=
 match v with (o,xs)=>match o with
 | Scope|Context=>formed (match o with Scope=>true|_=>false end)(nth 0 xs Zero)(nth 1 xs Zero)
 | _=>funded (match o with Tree=>true|_=>false end)(nth 0 xs Zero)(nth 1 xs Zero)(nth 2 xs Zero)(nth 3 xs Zero) end end.
Lemma valid G U K i a (M:derives G(CostProgram.model U K))(C:facts G U K(children i a)):
 derives G(meaning(output i a)).
Proof.
 destruct i;cbn [children facts] in C;repeat match goal with h:(_*_)%type|-_=>destruct h end;
 first[apply form_ground|apply form_empty|apply weight_sort|apply weight_nil|
 apply form_arrow|apply form_cons|apply weight_var|apply weight_lam|apply(weight_app _ _ _ _ _ _ (a 5))|apply weight_cons];
 first[eapply mass_bounds;[exact M|eassumption]|eapply weight_bounds;[exact M|eassumption]].
Qed.
Lemma head_small G V q p b (B:raw_fit G V q)(P:derives G(formed b q p)):
 raw_fit G(registers V)p.
Proof. eapply transitive;[|apply reg];eapply transitive;[exact(and_left _ _ _(and_right _ _ _ P))|
 apply ArithmeticSuccessorDeductions.successor_monotone,B]. Qed.
Lemma input_small G V t (H:raw_fit G V t):raw_fit G(registers V)t.
Proof. eapply transitive;[apply successor_right,H|apply reg]. Qed.
Lemma weight_small G V q d p k b (Q:raw_fit G V q)(D:raw_fit G V d)(F:derives G(funded b q d p k)):
 raw_fit G(registers V)k.
Proof. eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))|].
 apply price;[eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_left _ _ _ F)))|
 apply ArithmeticSuccessorDeductions.successor_monotone,Q]|exact D]. Qed.
Lemma form_row G V K b q p i a (hd:output i a=fm b q p)(Q:raw_fit G V q)
 (M:derives G(assume V K))(C:facts G(width V)K(children i a)):derives G(ask K(width V)(fm b q p)).
Proof.
 pose proof(valid _ _ _ _ _ M C) as F;rewrite hd in F.
 assert(B:derives G(formed b q p)) by (destruct b;exact F).
 rewrite <-hd;eapply write;[exact M|exact C|rewrite hd;apply room;[cbn;lia|]].
 intros z I;pose proof(input_small _ _ _ Q) as X;pose proof(head_small _ _ _ _ _ Q B) as Y.
 destruct (term_eq_dec z q) as [->|N];[exact X|]. assert (z=p) by (cbn in I;intuition congruence);subst;exact Y.
Qed.
Lemma weight_row G V K b q d p k i a (hd:output i a=wt b q d p k)(Q:raw_fit G V q)(D:raw_fit G V d)
 (M:derives G(assume V K))(C:facts G(width V)K(children i a)):derives G(weight V K b q d p).
Proof.
 pose proof(valid _ _ _ _ _ M C) as F;rewrite hd in F.
 assert(B:derives G(funded b q d p k)) by (destruct b;exact F).
 eapply pack_weight;[exact Q|exact D|exact B|rewrite <-hd;eapply write;[exact M|exact C|rewrite hd]].
 apply room;[cbn;lia|]. intros z I.
 pose proof(head_small _ _ _ _ _ Q (and_left _ _ _ B)) as pm.
 destruct (term_eq_dec z q) as [->|N];[apply input_small,Q|].
 destruct (term_eq_dec z d) as [->|N'];[apply input_small,D|].
 destruct (term_eq_dec z p) as [->|N''];[exact pm|].
 assert (z=k) by (cbn in I;intuition congruence);subst;exact(weight_small _ _ _ _ _ _ _ Q D B).
Qed.
