(** Failure at the three actual classifier arguments of Reading.close. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia Setoid.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Export EANativeTowerSemantics EAAckermannCutModels HFiniteMarginSemantics
  FullNATInterpretation EAPredicateFinitePrefix EAInterpretation SuperexponentialCut
  SumRelationalSemantics HInterpretation EASumSemantics.
From Pi1Limits Require Export FiniteCostRead.
From Pi1Limits Require DiagramReplay FiniteCostEA FiniteCostDiagram FirstOrderModel.
From CutTransfer Require Prefix.
From FiniteReflection Require Reading Inference.
Import FirstOrder FunctionalSyntax ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition vtop:term 3:=variable(fsucc(fsucc fzero)).
Definition vper:term 3:=variable(fsucc fzero).
Definition vdata:term 3:=variable fzero.
Section Model.
Context {M:ea_rel_structure}.
Local Abbreviation E:=(@expr M).
Let V:=arithmetic (M:=M).
Definition empty_env (_:Fin 0):E:=0.
Definition frame (top per data:E):=FirstOrderModel.extend V
 (FirstOrderModel.extend V(FirstOrderModel.extend V empty_env top)per)data.
Definition signed (top per data:E) g p:=
 FirstOrderModel.formula_at V(frame top per data)(Reading.test vtop vper vdata zero g) /\
 ~FirstOrderModel.formula_at V(frame top per data)(Reading.read vtop vper vdata zero p).
Lemma fails top per data g p (rows:signed top per data g p):
 ~FirstOrderModel.formula_at V empty_env(Reading.close g p).
Proof. intros all;exact(proj2 rows(all top per data(proj1 rows))). Qed.

Context (classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Theorem at_top g p c D n (z:eah_carrier M D) width L top per data
 (successor:er_successor M top D)(hz:er_zero M(eah_value M D z))
 (head:ean_field M c D(eah_value M D z)D)(trace:ent_tower_trace M c D n D)
 (radix:er_exponent M width D)(len:eval(words(slots_of g p)(lit D))L)
 (tbl:represented c D n z (slots_of g p)(FiniteCostDiagram.vocabulary g p)width L per data)
 (auth:Inference.genuine g)(bad:~er_formula_denote (eah_structure M c D n D D z)(fun _=>z)p):
 signed(lit top)(lit per)(lit data)g p.
Proof.
 pose proof(eah_tower_model M classic hm c D n D D z hz head trace)as hmodel.
 set(H:=eah_structure M c D n D D z);set(s:=slots_of g p);set(xs:=FiniteCostDiagram.vocabulary g p).
 assert(base:unary 0%nat(lit top)==lit D)by(apply literal_value;[exact hm|exists top;split;[apply er_eq_refl,A|exact successor]]).
 pose(st:=start classic hm c D n width z s hz).
 pose(left:=guard classic hm c D n width L per data z s xs(lit top)base radix len(hr_algebra H hmodel)tbl g O 0 _ ltac:(unfold xs,FiniteCostDiagram.vocabulary;apply incl_appl,incl_refl) (Nat.le_max_l _ _)st).
 pose(right:=agrees classic hm c D n width L per data z s xs(lit top)base radix len(hr_algebra H hmodel)tbl p O 0 _ ltac:(unfold xs,FiniteCostDiagram.vocabulary;apply incl_appr,incl_refl) (Nat.le_max_r _ _)st).
 unfold signed,V;rewrite(literal_read classic hm),(literal_guard classic hm);split.
 - apply(proj2 left),(FiniteCostEA.genuine H classic hmodel g auth).
 - intro yes;exact(bad(proj1 right yes)).
Qed.
Theorem at_table g p c D n (z:eah_carrier M D) width L per data
 (hz:er_zero M(eah_value M D z))(head:ean_field M c D(eah_value M D z)D)
 (trace:ent_tower_trace M c D n D)(radix:er_exponent M width D)
 (len:eval(words(slots_of g p)(lit D))L)
 (tbl:represented c D n z(slots_of g p)(FiniteCostDiagram.vocabulary g p)width L per data)
 (auth:Inference.genuine g)(bad:~er_formula_denote(eah_structure M c D n D D z)(fun _=>z)p):
 exists top,er_successor M top D /\ signed(lit top)(lit per)(lit data)g p.
Proof.
 destruct(ean_predecessor M classic hm D)as [top next].
 - intro iszero;exact(proj2_sig z(ean_zero_le M classic hm D _ iszero)).
 - exists top;split;[exact next|exact(at_top g p c D n z width L top per data next hz head trace radix len tbl auth bad)].
Qed.
Theorem from_tuple margin arity q (bd:bounded q)(wf:formula_wf TPred q=true)
 (sc:scoped arity q=true)(cls:closed(hfm_prefix arity q)=true)
 x (inside:eas_domain M superexp_cut_template x) params
 (below:forall i,(i<arity)%nat -> er_order M(params i)x)
 (bad:~sum_rel_denote M(eas_domain M superexp_cut_template)params q)b:
 let g:=Prefix.stage b in let p:=full_nat_translation margin(hfm_prefix arity q) in
 exists top per data D height cap,er_successor M top D /\
 eaa_index_span M(overhead(slots_of g p)(FiniteCostDiagram.vocabulary g p)+S margin)x height /\
 eas_domain M superexp_cut_template height /\ ent_bounded_tower M height cap /\
 er_order M per cap /\ er_order M data cap /\ signed(lit top)(lit per)(lit data)g p /\
 ~FirstOrderModel.formula_at V empty_env(Reading.close g p).
Proof.
 intros g p;destruct(FiniteCostPackTower.from_tuple M classic hm margin arity q bd wf sc cls x inside params below bad b)
 as(l & n & D & c & z & width & L & per & data & span & sn & hz & head & trace & fail & radix & len & pos &
 pc & dc & tbl & height & cap & dist & funded & tower & sp & sd).
 destruct(at_table g p c D n z width L per data hz head trace radix len tbl (Prefix.genuine b)fail)as [top [nt hit]].
 exists top,per,data,D,height,cap;split;[exact nt|split;[exact dist|split;[exact funded|split;[exact tower|
 split;[exact sp|split;[exact sd|split;[exact hit|exact(fails _ _ _ _ _ hit)]]]]]]].
Qed.
End Model.
Print Assumptions at_top.
Print Assumptions at_table.
Print Assumptions from_tuple.
