(** Syntactic free-variable bounds for arithmetic graphs and trace flattening. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermGraphs
 ArithmeticTraceSyntax ArithmeticClauseFormula.
Module ArithmeticFormulaScopes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTermGraphs.ArithmeticTermGraphs
 ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.
Fixpoint formula_scope n A:Prop:=match A with
 |Eq s t|Le s t=>term_bound s<=n /\ term_bound t<=n|Bot=>True
 |Imp A B|And A B|Or A B=>formula_scope n A /\ formula_scope n B
 |All A|Ex A=>formula_scope(S n)A end.
Definition atom_scope n a:Prop:=match a with
 |PEq x y|PLe x y|PSucc x y|PExp x y=>x<n /\ y<n
 |PZero x=>x<n|PAdd x y z|PMul x y z=>x<n /\ y<n /\ z<n end.
Fixpoint predicate_scope n A:Prop:=match A with
 |Atom a=>atom_scope n a|PBot=>True
 |PImp A B|PAnd A B|POr A B=>predicate_scope n A /\ predicate_scope n B
 |PAll b A|PEx b A=>b<n /\ predicate_scope(S n)A end.
Fixpoint trace_scope n A:Prop:=match A with
 |TEq s t|TLe s t=>term_bound s<=n /\ term_bound t<=n|TFalse=>True
 |TAnd A B|TOr A B=>trace_scope n A /\ trace_scope n B
 |TAll b A=>b<n /\ trace_scope(S n)A|TEx A=>trace_scope(S n)A end.
Lemma term_rename_scope t:forall k n rho,term_bound t<=k->
 (forall i,i<k->rho i<n)->term_bound(rename_term rho t)<=n.
Proof.
 induction t as[i| |t IHt|t1 IHt1 t2 IHt2|t1 IHt1 t2 IHt2|t IHt];intros k n rho HT HR;cbn [term_bound rename_term]in *;try lia.
 - specialize(HR i ltac:(lia));lia.
 - eapply IHt;eassumption.
 - pose proof(IHt1 k n rho ltac:(lia)HR);pose proof(IHt2 k n rho ltac:(lia)HR);lia.
 - pose proof(IHt1 k n rho ltac:(lia)HR);pose proof(IHt2 k n rho ltac:(lia)HR);lia.
 - eapply IHt;eassumption.
Qed.
Lemma term_shift_scope n t:term_bound t<=n->term_bound(shift_term t)<=S n.
Proof. intro H;eapply term_rename_scope;[exact H|intros;lia]. Qed.
Lemma predicate_embed_scope A:forall n,predicate_scope n A->formula_scope n(embed A).
Proof.
 induction A as[p| |A IHA1 B IHA2|A IHA1 B IHA2|A IHA1 B IHA2|b A IHA|b A IHA];intros n H;cbn [predicate_scope embed formula_scope]in *.
 - destruct p;cbn [atom_scope embed_atom formula_scope term_bound]in *;lia.
 - exact I.
 - destruct H;split;auto.
 - destruct H;split;auto.
 - destruct H;split;auto.
 - destruct H as[HB HA];cbn [BAll formula_scope shift_term rename_term term_bound];split;[lia|apply IHA,HA].
 - destruct H as[HB HA];cbn [BEx formula_scope shift_term rename_term term_bound];split;[lia|apply IHA,HA].
Qed.
Theorem graph_scope t:forall k n w rho z,term_bound t<=k->w<n->z<n->
 (forall i,i<k->rho i<n)->predicate_scope n(graph w rho t z).
Proof.
 induction t as[i| |t IHt|t1 IHt1 t2 IHt2|t1 IHt1 t2 IHt2|t IHt];intros k n w rho z HT HW HZ HR;
 cbn [graph predicate_scope atom_scope]in *;cbn [term_bound]in HT.
 - split;[apply HR;lia|exact HZ].
 - exact HZ.
 - split;[exact HW|];split;[eapply IHt;try eassumption;try lia;intros;specialize(HR i H);lia|lia].
 - split;[exact HW|];split;[lia|];split.
   + eapply IHt1 with(k:=k);try lia;intros;specialize(HR i H);lia.
   + split;[eapply IHt2 with(k:=k);try lia;intros;specialize(HR i H);lia|lia].
 - split;[exact HW|];split;[lia|];split.
   + eapply IHt1 with(k:=k);try lia;intros;specialize(HR i H);lia.
   + split;[eapply IHt2 with(k:=k);try lia;intros;specialize(HR i H);lia|lia].
 - split;[exact HW|];split;[eapply IHt;try eassumption;try lia;intros;specialize(HR i H);lia|lia].
Qed.
Theorem flatten_scope A:forall k n w rho,trace_scope k A->w<n->
 (forall i,i<k->rho i<n)->predicate_scope n(flatten w rho A).
Proof.
 induction A as[s t|s t| |A IHA1 B IHA2|A IHA1 B IHA2|b A IHA|A IHA];intros k n w rho HA HW HR;cbn [trace_scope flatten flatten_atom predicate_scope atom_scope]in *.
 - destruct HA as[HS HT];split;[exact HW|];split;[lia|];split.
   + eapply graph_scope;try eassumption;try lia;intros;specialize(HR i H);lia.
   + split;[eapply graph_scope;try eassumption;try lia;intros;specialize(HR i H);lia|lia].
 - destruct HA as[HS HT];split;[exact HW|];split;[lia|];split.
   + eapply graph_scope;try eassumption;try lia;intros;specialize(HR i H);lia.
   + split;[eapply graph_scope;try eassumption;try lia;intros;specialize(HR i H);lia|lia].
 - exact I.
 - destruct HA;split;[eapply IHA1|eapply IHA2];eassumption.
 - destruct HA;split;[eapply IHA1|eapply IHA2];eassumption.
 - destruct HA as[HB HA];split;[apply HR,HB|].
   eapply IHA;[exact HA|lia|intros[|i]Hi;cbn [lift_rename];[lia|specialize(HR i ltac:(lia));lia]].
 - split;[exact HW|].
   eapply IHA;[exact HA|lia|intros[|i]Hi;cbn [lift_rename];[lia|specialize(HR i ltac:(lia));lia]].
Qed.
End ArithmeticFormulaScopes.
Print Assumptions ArithmeticFormulaScopes.flatten_scope.
