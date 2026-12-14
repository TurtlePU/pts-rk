(** The three arbitrary numerical parameters of the original closed R
    sentence. A failed bounded test gives an actual negative R deduction,
    including for tables that do not encode a level of the hierarchy. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Interpretation_of_R Require DirectRStructural.
From PTSrk.Combinatory Require NativeCanonicity.
From Hw Require Syntax.
From Robinson Require Import FiniteFold ModelDiagram.
From ModelData Require Lookup SliceTable.
From ModelTruth Require Table.
From FiniteReflection Require Reading Diagram Specialize.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Unset Implicit Arguments.

Definition over top f:=forallb f (seq 0 (S top)).
Lemma over_true top f:over top f=true <-> forall x,x<=top -> f x=true.
Proof. unfold over;rewrite forallb_forall;setoid_rewrite in_seq;split;intros all x h;apply all;lia. Qed.
Lemma over_counter top f:over top f=false -> exists i,i<=top /\ f i=false.
Proof.
 assert (pick:forall xs,forallb f xs=false -> exists i,In i xs /\ f i=false).
 { induction xs as [|i xs ih];cbn;[discriminate|].
   destruct(f i)eqn:seen;[intros no;destruct(ih no)as [x [? ?]];exists x;auto|intros;exists i;auto]. }
 intros no;destruct(pick _ no)as [i [where_i denied]];apply in_seq in where_i;exists i;split;[lia|exact denied].
Qed.

Section Parameters.
Variables top period payload:nat.
Definition push (e i:nat):=i+e*S top.
Fixpoint read p e:bool:=match p with
 | H.Imp a b=>implb(read a e)(read b e)
 | H.Not a=>negb(read a e)
 | H.All a=>over top (fun i=>read a (push e i))
 | a=>SliceTable.test period payload (Table.id a) e end.
Fixpoint guard g e:bool:=match g with
 | Reading.leaf p=>read p e | Reading.fork l r=>guard l e && guard r e
 | Reading.bind l=>over top(fun i=>guard l(push e i)) end.
Definition row p:Diagram.family:=fun n env=>Reading.read(numeral top)(numeral period)(numeral payload)env p.
Definition assumptions g:Diagram.family:=fun n env=>Reading.test(numeral top)(numeral period)(numeral payload)env g.
Lemma row_stable p:Diagram.stable(row p).
Proof. intros m n s e;unfold row;now rewrite Reading.read_sub,!subst_numeral. Qed.
Lemma guard_stable g:Diagram.stable(assumptions g).
Proof. intros m n s e;unfold assumptions;now rewrite Reading.test_sub,!subst_numeral. Qed.

Lemma universal_report F (stable:Diagram.stable F) (f:nat->bool) e n G
 (ih:forall m J i, i<=top -> reports J(F m(numeral(push e i)))(f i=true)):
 reports G(Diagram.all_at F n top e)(over top f=true).
Proof.
 split.
 - intros yes;apply(Diagram.all_yes F stable);intros m J i hi.
   apply(proj1(ih m J i hi)),(proj1(over_true top f)yes),hi.
 - intros denied;assert(no:over top f=false)by(destruct(over top f);congruence).
   destruct(over_counter _ _ no)as [i [hi fail]];apply(Diagram.all_no F stable _ _ _ _ i hi).
   intros m J;apply(proj2(ih m J i hi));congruence.
Qed.
Lemma atom_report a e n G:
 @reports n G (Lookup.row(numeral period)(numeral payload)(numeral(Table.id a))(numeral e))
  (SliceTable.test period payload(Table.id a)e=true).
Proof.
 unfold reports;rewrite SliceTable.test_spec;apply Lookup.at_numerals.
Qed.
Theorem report p:forall e n G,reports G(row p n(numeral e))(read p e=true).
Proof.
 induction p as [a b|r a|r a b|r a b c|p ih q jh|p ih|p ih];intros e n G;
 try solve[apply atom_report].
 - change(reports G (implication(row p n(numeral e))(row q n(numeral e)))
      (implb(read p e)(read q e)=true)).
   unfold reports;rewrite implb_true_iff;apply imp_report;auto using Bool.bool_dec.
 - change(reports G (neg(row p n(numeral e)))(negb(read p e)=true)).
   pose proof(@imp_report n G _ _ _ _ (Bool.bool_dec (read p e) true)(ih e n G)(false_report G))as h.
   destruct(read p e);cbn [negb] in *;destruct h;split;intros;intuition discriminate.
 - unfold row at 1;cbn [Reading.read];unfold Reading.raise;rewrite !rename_numeral.
   apply(universal_report (row p)(row_stable p));intros;apply ih.
Qed.
Lemma admission g:forall e n G,guard g e=true -> derives G(assumptions g n(numeral e)).
Proof.
 induction g as [a|l ih r jh|l ih];intros e n G ok.
 - apply(proj1(report a e n G)),ok.
 - apply andb_true_iff in ok as [left right];apply conjunction_intro;[apply ih|apply jh];assumption.
 - unfold assumptions;cbn [Reading.test];unfold Reading.raise;rewrite !rename_numeral.
   apply(Diagram.all_yes(assumptions l)(guard_stable l));intros m J i hi;apply ih.
   exact(proj1(over_true _ _)ok i hi).
Qed.

Definition verdict g p:=implb(guard g 0)(read p 0).
Theorem refuter g p (no:verdict g p=false):@derives 0 [] (neg(Reading.close g p)).
Proof.
 unfold verdict in no;destruct(guard g 0)eqn:accept;[|discriminate].
 apply implication_intro;pose(G:=[Reading.close g p]).
 pose proof(@Specialize.specialize_diagram g p G (numeral top)(numeral period)(numeral payload)(here_rule [] _))as use.
 exact(implication_elim _ _ _ _ (proj2(report p 0 0 G)ltac:(cbn in no;congruence))
        (implication_elim _ _ _ _ use(admission g 0 0 G accept))).
Qed.
Theorem from_witness b p (term:Transfer.closed_at(Transfer.diagram_type b p)):
 verdict (Prefix.stage b) p=true.
Proof.
 destruct(verdict _ _)eqn:ok;[reflexivity|exfalso].
 destruct (DirectRTheorem7.Theorem7.effective_deduction _ (refuter _ _ ok)) as [u negated].
 destruct term as [t typed]. exact(NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)
  (DirectRStructural.Structural.arrow_application _ _ _ _ _ negated typed)).
Qed.
End Parameters.
Print Assumptions report.
Print Assumptions refuter.
Print Assumptions from_witness.
