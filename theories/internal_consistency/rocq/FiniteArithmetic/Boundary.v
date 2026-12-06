From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax HSetoidSemantics FullNATInterpretation
 HFiniteMarginSemantics EAInterpretation RelationalInterpretation.
From FiniteArithmetic Require Atoms GraphTable Quantifiers.
From CutTransfer Require Ground Transfer.
Unset Implicit Arguments.

Definition graphs p := exists o i j l,p=GraphTable.field o i j l.
Lemma full p (b:bounded p): formula_wf TPred p=true -> Quantifiers.fragment graphs p.
Proof.
 induction b;intro lang;cbn [formula_wf]in lang;
 repeat match goal with h:(_ && _)%bool=true |- _=>apply andb_true_iff in h as [? ?] end;
 repeat match goal with h:term_wf TPred (Var _)=true |- _=>clear h | h:term_wf TPred ?t=true |- _=>
  destruct(predicate_term_is_variable t h)as [? ->];clear h end.
 - constructor.
 - destruct r;try discriminate;constructor.
 - destruct r as [|[|[|r]]];try discriminate;[apply Quantifiers.order|apply Quantifiers.successor|apply Quantifiers.graph].
   exists GraphTable.power,x0,0,x;reflexivity.
 - destruct r as [|[|r]];try discriminate;apply Quantifiers.graph;
   [exists GraphTable.plus|exists GraphTable.times];do 3 eexists;reflexivity.
 - constructor;auto.
 - constructor;auto.
 - match goal with occ:occurs_term 0 (Var ?n)=false |- _=>destruct n end;try discriminate;apply Quantifiers.universal,IHb;assumption.
Qed.
Theorem checked k m p (good:GraphTable.test k=true)(b:bounded p)(wf:formula_wf TPred p=true) :
 Quantifiers.accurate k m p.
Proof.
 apply(Quantifiers.extend k m graphs);[intros f [o [i [j [l ->]]]];apply GraphTable.on_vars,good|apply full;auto].
Qed.
Definition refute m b xs q (bounds:bounded q)(wf:formula_wf TPred q=true)(sc:scoped(length xs)q=true)
 (good:GraphTable.test(Ground.largest xs+m)=true)(bad:~predicate_arithmetic_denote(Ground.assignment xs)q) :=
 @Transfer.refute b _ _ (Quantifiers.from_row m xs q (checked _ _ _ good bounds wf) sc bad).

Example level_zero : GraphTable.test 0=true.
Proof. vm_compute;reflexivity. Qed.
Example level_one : GraphTable.test 1=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions checked.
Print Assumptions refute.
Print Assumptions level_zero.
Print Assumptions level_one.
