(** Admission is checked by the shape of the assumptions alone. No constructor
    accepts the conclusion of an EA deduction as a premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From DirectWindow Require Import Replay Window Ladder.
Import E ListNotations.
Inductive genuine : formula -> Type :=
| trivial : genuine unit
| original a : A.axiom a -> genuine a
| both a b : genuine a -> genuine b -> genuine(And a b)
| binder a : genuine a -> genuine(All a)
| rename f a : genuine a -> genuine(rename_formula f a)
| entering a : genuine(promote a)
| leaving a : genuine(lower a)
| instance a t : genuine(Imp(All a)(inst t a))
| witness a t : genuine(Imp(inst t a)(Ex a))
| replacement s t a : genuine(Imp(Eq s t)(Imp(inst s a)(inst t a))).
Lemma kept G : genuine(keep G).
Proof. induction G;simpl;[exact trivial|apply both;auto using entering]. Defined.
Definition inventory {G a} (d:A.derives G a) : genuine(guard d).
Proof. induction d;cbn [guard];auto 12 using trivial,original,both,binder,rename,kept,leaving,instance,witness,replacement. Defined.
Lemma sound {a} (g:genuine a) : forall v, holds v a.
Proof.
 induction g;intro v;cbn [holds lower promote unit];try reflexivity;
 try solve [auto using A.axioms_true|apply rename_formula_value,IHg];
 try solve [split;auto|apply IHg|apply inst_value|rewrite inst_value;eauto].
 - intros h x;apply shift_formula_value,h.
 - intros [x h];apply(proj1(shift_formula_value _ _ _) h).
 - apply A.equality_replacement_true.
Qed.
Print Assumptions inventory.
Print Assumptions sound.
