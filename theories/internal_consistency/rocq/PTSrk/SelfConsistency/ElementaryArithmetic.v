(** An independent EA proof calculus. The ten arithmetic schemes and bounded
    induction are the axiomatization in Pakhomov, section 3.2. Logical rules
    are ordinary classical first-order natural deduction with equality.
    Object-language axioms are constructors, never Rocq axioms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax.
Import ListNotations.
Module ElementaryArithmetic.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Definition next_subst i:=match i with 0=>Succ(Var 0)|S i=>Var(S i)end.
Inductive axiom:formula->Type:=
 |successor_nonzero t:axiom(Not(Eq(Succ t)Zero))
 |successor_injective s t:axiom(Imp(Eq(Succ s)(Succ t))(Eq s t))
 |addition_zero t:axiom(Eq(Add t Zero)t)
 |addition_successor s t:axiom(Eq(Add s(Succ t))(Succ(Add s t)))
 |multiplication_zero t:axiom(Eq(Mul t Zero)Zero)
 |multiplication_successor s t:axiom(Eq(Mul s(Succ t))(Add(Mul s t)s))
 |exponent_zero:axiom(Eq(Exp Zero)(Succ Zero))
 |exponent_successor t:axiom(Eq(Exp(Succ t))(Add(Exp t)(Exp t)))
 |order_zero t:axiom(Iff(Le t Zero)(Eq t Zero))
 |order_successor s t:axiom(Iff(Le s(Succ t))(Or(Le s t)(Eq s(Succ t))))
 |bounded_induction A:bounded A->axiom
   (Imp(And(inst Zero A)(All(Imp A(subst_formula next_subst A))))(All A)).

Inductive derives:list formula->formula->Type:=
 |assumption G A:In A G->derives G A
 |arithmetic G A:axiom A->derives G A
 |weaken G H A:incl G H->derives G A->derives H A
 |renaming G A f:derives G A->derives(map(rename_formula f)G)(rename_formula f A)
 |imp_intro G A B:derives(A::G)B->derives G(Imp A B)
 |imp_elim G A B:derives G(Imp A B)->derives G A->derives G B
 |and_intro G A B:derives G A->derives G B->derives G(And A B)
 |and_left G A B:derives G(And A B)->derives G A
 |and_right G A B:derives G(And A B)->derives G B
 |or_left G A B:derives G A->derives G(Or A B)
 |or_right G A B:derives G B->derives G(Or A B)
 |or_elim G A B C:derives G(Or A B)->derives(A::G)C->derives(B::G)C->derives G C
 |false_elim G A:derives G Bot->derives G A
 |classical G A:derives G(Or A(Not A))
 |all_intro G A:derives(map shift_formula G)A->derives G(All A)
 |all_elim G A t:derives G(All A)->derives G(inst t A)
 |ex_intro G A t:derives G(inst t A)->derives G(Ex A)
 |ex_elim G A B:derives G(Ex A)->derives(A::map shift_formula G)(shift_formula B)->derives G B
 |eq_reflexivity G t:derives G(Eq t t)
 |eq_subst G s t A:derives G(Eq s t)->derives G(inst s A)->derives G(inst t A).

Theorem axioms_true A(d:axiom A):forall v,holds v A.
Proof.
 induction d;intro v;cbn [holds Not Iff term_value];try nia.
 all: try(cbn [Nat.pow];lia).
 intros[H0 Hstep]x;induction x as[|x IH].
   + apply inst_value in H0;exact H0.
   + specialize(Hstep x IH);apply subst_formula_value in Hstep.
     apply(holds_ext A(fun i=>term_value(extend x v)(next_subst i))(extend(S x)v));
       [intros[|i];reflexivity|exact Hstep].
Qed.

Definition identity G A:derives G(Imp A A):=imp_intro G A A(assumption(A::G)A(or_introl eq_refl)).
Definition project_left G A B:derives G(Imp(And A B)A):=
 imp_intro G(And A B)A(and_left(And A B::G)A B(assumption(And A B::G)(And A B)(or_introl eq_refl))).
Definition project_right G A B:derives G(Imp(And A B)B):=
 imp_intro G(And A B)B(and_right(And A B::G)A B(assumption(And A B::G)(And A B)(or_introl eq_refl))).

(** A syntactic audit of the logical equality rules: their soundness does
    not invoke arithmetic induction or the truth of a source checker. *)
Theorem equality_replacement_true s t A v:
 holds v(Eq s t)->holds v(inst s A)->holds v(inst t A).
Proof. cbn [holds];rewrite !inst_value;intros E H;rewrite <-E;exact H. Qed.

(** Standard-model soundness is stated with its explicit classical-logical
    premise. No instance of this theorem is needed to manufacture a deduction;
    all proofs exported to EA are actual [derives] constructor data. *)
Theorem deduction_true
 (EM:forall P:Prop,P\/not P)G A(d:derives G A):
 forall v,(forall B,In B G->holds v B)->holds v A.
Proof.
 induction d;intros v HG;cbn [holds] in *.
 - apply HG;exact i.
 - apply axioms_true;exact a.
 - apply IHd;intros B HB;apply HG,i,HB.
 - apply rename_formula_value;apply IHd;intros B HB;apply rename_formula_value,HG;apply in_map;exact HB.
 - intro HA;apply IHd;intros C[<-|HC];auto.
 - apply IHd1;auto.
 - split;auto.
 - apply IHd in HG;exact(proj1 HG).
 - apply IHd in HG;exact(proj2 HG).
 - left;auto.
 - right;auto.
 - destruct(IHd1 v HG)as[HA|HB];[apply IHd2|apply IHd3];intros D[<-|HD];auto.
 - exfalso;exact(IHd v HG).
 - apply EM.
 - intro x;apply IHd;intros B HB;apply in_map_iff in HB as[C[<- HC]];
     apply shift_formula_value,HG,HC.
 - apply inst_value;apply IHd,HG.
 - exists(term_value v t);apply inst_value,IHd,HG.
 - destruct(IHd1 v HG)as[x HA];apply(shift_formula_value B v x);apply IHd2.
   intros C[<-|HC];[exact HA|];apply in_map_iff in HC as[D[<- HD]];apply shift_formula_value,HG,HD.
 - reflexivity.
 - eapply equality_replacement_true;[apply IHd1|apply IHd2];exact HG.
Qed.
End ElementaryArithmetic.
Print Assumptions ElementaryArithmetic.axioms_true.
Print Assumptions ElementaryArithmetic.equality_replacement_true.
Print Assumptions ElementaryArithmetic.deduction_true.
