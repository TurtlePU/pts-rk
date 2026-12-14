(** Every raw pair has an independently constructed native comparison trace.
    Its indices use the existing literal traversal and comparator programs,
    not their Boolean answers. Conversion along the proved downward bridge
    connects those programs to the C1-indexed constructor endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceCarrierBridge ResourceComparisonOperations ResourceComparisonConstructors
 CodeComparisonRealization NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceComparisonRealization.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module Bridge := ResourceCarrierBridge.ResourceCarrierBridge.
Module O := ResourceComparisonOperations.ResourceComparisonOperations.
Module C := ResourceComparisonConstructors.ResourceComparisonConstructors.
Module Old := InternalCarrier.InternalCarrier.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module CR := CodeComparisonRealization.CodeComparisonRealization.
Module GT := GuardedTables.GuardedTables.
Module CC := CheckerComparisons.CheckerComparisons.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Definition ZipTerm(x y:closed_term) := CMP.zip_at(Bridge.down_at x)(Bridge.down_at y).
Definition TraceTerm x y z b := NB.apply_spine O.trace [x;y;z;b].
Definition zip := CR.quote_zip.
Definition result := CR.comparison.
Lemma zip_sorted x y : Typed ε x BC.carrier -> Typed ε y BC.carrier ->
 Typed ε(ZipTerm x y)(𝓤 4).
Proof.
 intros Hx Hy;unfold ZipTerm,CMP.zip_at;rewrite lift_closed_zero.
 eapply arrow_application;[eapply arrow_application;[exact CMP.zip_sorted|
  apply Bridge.down_application,Hx]|apply Bridge.down_application,Hy].
Qed.
Theorem zip_typed x y : Typed ε(zip x y)(ZipTerm(BC.quote x)(BC.quote y)).
Proof.
 eapply tConv;[apply CR.quote_zip_typed|apply zip_sorted;apply BC.quote_typed|].
 unfold ZipTerm,CMP.zip_at;apply beta_app;
 [apply beta_app;[reflexivity|symmetry;apply Bridge.down_quote_beta]|
  symmetry;apply Bridge.down_quote_beta].
Qed.
Theorem result_typed x y : Typed ε(result x y)GT.boolean.
Proof. apply CR.comparison_typed. Qed.
Theorem result_beta x y : result x y =ᵝ GT.point(CC.code_eqb x y).
Proof. apply CR.comparison_beta. Qed.

Lemma trace_application_sorted x y z b :
 Typed ε x BC.carrier -> Typed ε y BC.carrier ->
 Typed ε z(ZipTerm x y) -> Typed ε b GT.boolean ->
 Typed ε(TraceTerm x y z b)(𝓤 8).
Proof.
 intros Hx Hy Hz Hb;unfold TraceTerm.
 eapply NB.named_spine_application with(fields:=O.indices)(e:=fun _=>None)
  (body:=NSort 8)(F:=O.trace_type).
 - unfold O.indices;repeat(eapply NB.named_spine_cons;[reflexivity|
    first[exact Hx|exact Hy|exact Hz|exact Hb]|]);constructor.
 - apply NT.close_evaluate.
 - reflexivity.
 - apply O.trace_sorted.
Qed.
Lemma trace_convert x y z b z' b' h :
 Typed ε h(TraceTerm x y z b) -> Typed ε x BC.carrier -> Typed ε y BC.carrier ->
 Typed ε z'(ZipTerm x y) -> Typed ε b' GT.boolean ->
 z =ᵝ z' -> b =ᵝ b' -> Typed ε h(TraceTerm x y z' b').
Proof.
 intros H Hx Hy Hz Hb Ez Eb;eapply tConv;[exact H|now apply trace_application_sorted|].
 unfold TraceTerm,NB.apply_spine;cbn[fold_left].
 apply beta_app;[apply beta_app;[reflexivity|exact Ez]|exact Eb].
Qed.

Lemma evaluate_closed0 c(e:NT.environment 0) : NT.evaluate(NClosed c)e=Some c.
Proof. cbn[NT.evaluate];now rewrite lift_closed_zero. Qed.
Lemma evaluate_application0 f x(e:NT.environment 0)u v :
 NT.evaluate f e=Some u -> NT.evaluate x e=Some v ->
 NT.evaluate(NApp f x)e=Some(app u v).
Proof. intros Hf Hx;cbn[NT.evaluate];now rewrite Hf,Hx. Qed.
Ltac evaluate_result :=
 cbn[O.Trace O.Zip ZipTerm CMP.zip_at O.AtomZip O.PairAtomZip O.PairZip O.Test O.Down O.And
 BC.Node GT.F napps fold_left TraceTerm NB.apply_spine Bridge.down_at BC.PairTerm];
 repeat first[apply evaluate_application0|apply evaluate_closed0|reflexivity].

Ltac named_argument H :=
 eapply NB.named_spine_cons;[|exact H|];[evaluate_result|].

Definition atom_application t y g := NB.apply_spine(C.atom_trace t)[y;g].
Lemma atom_application_typed t y g :
 Typed ε y BC.carrier -> Typed ε g(app BC.gen y) ->
 Typed ε(atom_application t y g)
  (TraceTerm(BC.atom t)y(app(CMP.atom_zip t)(Bridge.down_at y))
    (app(CMP.is_atom t)(Bridge.down_at y))).
Proof.
 intros Hy Hg;unfold atom_application;eapply NB.named_spine_application with
  (fields:=O.atom_args)(e:=fun _=>None)(F:=C.atom_trace_type t)
  (body:=O.Trace(NClosed(BC.atom t))(NVar 201)(O.AtomZip t(NVar 201))(O.Test t(NVar 201))).
 - unfold O.atom_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hy|exact Hg]|]);constructor.
 - destruct t;apply NT.close_evaluate.
 - evaluate_result.
 - apply C.atom_trace_typed.
Qed.
Definition pair_atom_application t x y := NB.apply_spine(C.pair_atom_trace t)[x;y].
Lemma pair_atom_application_typed t x y :
 Typed ε x BC.carrier -> Typed ε y BC.carrier ->
 Typed ε(pair_atom_application t x y)
 (TraceTerm(BC.PairTerm x y)(BC.atom t)
  (app(app(CMP.pair_atom_zip t)(Bridge.down_at x))(Bridge.down_at y))(GT.point false)).
Proof.
 intros Hx Hy;unfold pair_atom_application;eapply NB.named_spine_application with
  (fields:=O.pair_atom_args)(e:=fun _=>None)(F:=C.pair_atom_trace_type t)
  (body:=O.Trace(BC.Node(NVar 201)(NVar 202))(NClosed(BC.atom t))
    (O.PairAtomZip t(NVar 201)(NVar 202))GT.F).
 - unfold O.pair_atom_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hx|exact Hy]|]);constructor.
 - destruct t;apply NT.close_evaluate.
 - evaluate_result.
 - apply C.pair_atom_trace_typed.
Qed.
Definition pair_application a b c d z w p q h k :=
 NB.apply_spine C.pair_trace[a;b;c;d;z;w;p;q;h;k].
Lemma pair_application_typed a b c d z w p q h k :
 Typed ε a BC.carrier -> Typed ε b BC.carrier -> Typed ε c BC.carrier -> Typed ε d BC.carrier ->
 Typed ε z(ZipTerm a c) -> Typed ε w(ZipTerm b d) ->
 Typed ε p GT.boolean -> Typed ε q GT.boolean ->
 Typed ε h(TraceTerm a c z p) -> Typed ε k(TraceTerm b d w q) ->
 Typed ε(pair_application a b c d z w p q h k)
 (TraceTerm(BC.PairTerm a b)(BC.PairTerm c d)
  (NB.apply_spine CMP.pair_pair_zip[Bridge.down_at a;Bridge.down_at b;Bridge.down_at c;Bridge.down_at d;z;w])
  (app(app CMP.conjunction p)q)).
Proof.
 intros Ha Hb Hc Hd Hz Hw Hp Hq Hh Hk;unfold pair_application.
 eapply NB.named_spine_application with(fields:=C.pair_trace_args)(e:=fun _=>None)
  (F:=C.pair_trace_type)(body:=O.Trace(BC.Node(NVar 201)(NVar 202))(BC.Node(NVar 203)(NVar 204))
   (O.PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206))
   (O.And(NVar 207)(NVar 208))).
 - unfold C.pair_trace_args,O.pair_args;cbn[List.app].
   named_argument Ha.
   named_argument Hb.
   named_argument Hc.
   named_argument Hd.
   named_argument Hz.
   named_argument Hw.
   named_argument Hp.
   named_argument Hq.
   named_argument Hh.
   named_argument Hk.
   constructor.
 - apply NT.close_evaluate.
 - evaluate_result.
 - apply C.pair_trace_typed.
Qed.

Fixpoint witness(x y:code):closed_term :=
 match x,y with
 |Atom t,y=>atom_application t(BC.quote y)(BC.generation4 y)
 |Pair a b,Atom t=>pair_atom_application t(BC.quote a)(BC.quote b)
 |Pair a b,Pair c d=>pair_application(BC.quote a)(BC.quote b)(BC.quote c)(BC.quote d)
   (zip a c)(zip b d)(result a c)(result b d)(witness a c)(witness b d)
 end.
Theorem witness_typed x y :
 Typed ε(witness x y)(TraceTerm(BC.quote x)(BC.quote y)(zip x y)(result x y)).
Proof.
 revert y;induction x as[t|a IHa b IHb];intro y.
 - eapply trace_convert;[apply atom_application_typed;auto using BC.quote_typed,BC.generation4_typed|
    apply BC.quote_typed|apply BC.quote_typed|apply zip_typed|apply result_typed| |].
   + apply beta_app;[reflexivity|apply Bridge.down_quote_beta].
   + transitivity(app(CMP.is_atom t)(Old.quote y));
     [apply beta_app;[reflexivity|apply Bridge.down_quote_beta]|symmetry;apply CR.compare_atom_beta].
 - destruct y as[t|c d].
   + eapply trace_convert;[apply pair_atom_application_typed;apply BC.quote_typed|
      apply BC.quote_typed|apply BC.quote_typed|apply zip_typed|apply result_typed| |].
     * apply beta_app;[apply beta_app;[reflexivity|apply Bridge.down_quote_beta]|apply Bridge.down_quote_beta].
     * symmetry;apply CR.compare_pair_atom_beta.
   + eapply trace_convert;[apply pair_application_typed;auto using BC.quote_typed,zip_typed,result_typed|
      apply BC.quote_typed|apply BC.quote_typed|apply zip_typed|apply result_typed| |].
     * unfold NB.apply_spine;cbn[fold_left];apply beta_app;[|reflexivity];apply beta_app;[|reflexivity].
       apply beta_app;[apply beta_app;[apply beta_app;[apply beta_app;[reflexivity|
         apply Bridge.down_quote_beta]|apply Bridge.down_quote_beta]|apply Bridge.down_quote_beta]|apply Bridge.down_quote_beta].
     * symmetry;apply CR.compare_pair_pair_beta.
Qed.
Print Assumptions zip_typed.
Print Assumptions result_typed.
Print Assumptions result_beta.
Print Assumptions witness_typed.
End ResourceComparisonRealization.
