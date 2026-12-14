From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine.
From PTSrk.ExplicitPTS Require CompactRefinement Projection.
From PTSrk.MM0Compiler.Explicit Require SymbolicWire ConversionWire StockRelease ByteRelease.
Import ListNotations.

(** On the four byte programs the two demands are a universe and literal
    equality. Global indices survive entry into a binder; local 0 names
    the identity argument. No reduction path or abbreviation is executed. *)
Definition arrow a b := node prod_tag (symbol a) (symbol b).
Definition proof e := match e with
| ConversionWire.plain (SymbolicWire.mark n)=>sort_code n
| ConversionWire.plain SymbolicWire.fresh=>product_code (sort_code 0) (sort_code 0)
| ConversionWire.plain (SymbolicWire.port a _)=>
  lambda_code (occurrence (symbol a)) (symbol a) (occurrence (index 0))
| ConversionWire.cite j _ _=>occurrence (symbol j) end.
Definition statement e := match e with
| ConversionWire.plain (SymbolicWire.mark _)=>rank 0
| ConversionWire.plain SymbolicWire.fresh=>rank 1
| ConversionWire.plain (SymbolicWire.port a b) | ConversionWire.cite _ a b=>arrow a b end.
Definition append lib e := next_entry lib (proof e) (statement e).
Definition library_of := fold_left append.
Lemma written_library {g} F m es : @StockRelease.written g F m es ->
  library_of es empty_lib=CompactRefinement.encode_file F.
Proof. induction 1;[reflexivity|..];unfold library_of in *;rewrite fold_left_app,IHwritten;reflexivity. Qed.

Definition test (G:bank) e := match e with
| ConversionWire.plain (SymbolicWire.port a b)=>
  match G a with rank _=>a=?b|_=>false end
| ConversionWire.cite j a b=>if tree_eq (G j) (arrow a b) then true else false
| _=>true end.
Definition demand G e:=out (compare (inferred (out (execute (proof e) 0 blank_bank G))) (statement e)).
Lemma compare_exact q t : out (compare (Some q) t)=true <-> meaning q=t.
Proof. rewrite compare_output;apply compare_view_exact. Qed.
Lemma literal a b : out (compare (Some (plain (arrow a a))) (arrow a b))=(a=?b).
Proof. apply Bool.eq_true_iff_eq;rewrite compare_exact,Nat.eqb_eq;unfold arrow;cbn [meaning];split;congruence. Qed.
Theorem one_entry G e : demand G e=test G e.
Proof. destruct e as [[n| |a b]|j a b];[reflexivity|reflexivity| |].
  - assert (same:out (compare (Some (displaced 1 (symbol a))) (symbol a))=true)
      by (apply compare_exact;reflexivity).
    unfold demand;cbn [proof statement execute sequence out pure read_occ store erased inferred
      Nat.ltb Nat.leb Nat.sub Nat.eqb demand_rank head_rank];rewrite same.
    cbn [test];destruct (G a);cbn [is_rank];try reflexivity;apply literal.
  - change (out (compare (Some (displaced 0 (G j))) (arrow a b)) =
      (if tree_eq (G j) (arrow a b) then true else false)).
    apply Bool.eq_true_iff_eq;rewrite compare_exact;unfold meaning;rewrite Projection.lift_zero.
    destruct (tree_eq (G j) (arrow a b));split;congruence.
Qed.

(* Source-order stock loop. A file returns at the first failed entry. The
   reader has already checked each absolute index against its current slot. *)
Fixpoint check top G es := match es with
| []=>true
| e::rest=>test G e && check (S top) (store G top (statement e)) rest end.
Definition accepted_bytes xs := match ByteRelease.read xs with
| Some(_,es)=>check 0 blank_bank es |None=>false end.
Lemma check_loop es lib : accepted (out (verify (library_of es lib))) =
  accepted (out (verify lib)) && check (count (out (verify lib))) (statements (out (verify lib))) es.
Proof. revert lib;induction es as [|e es IH];intro lib.
  - cbn [library_of fold_left check];now rewrite andb_true_r.
  - change (library_of (e::es) lib) with (library_of es (append lib e)).
    rewrite IH;cbn [append verify sequence out pure accepted count statements check].
    pose proof (one_entry (statements (out (verify lib))) e) as T;unfold demand in T. rewrite T;destruct (accepted (out (verify lib)));reflexivity.
Qed.
Theorem checks xs cr es : ByteRelease.read xs=Some(cr,es) ->
  accepted_bytes xs=accepted (out (verify (library_of es empty_lib))).
Proof. intro H;unfold accepted_bytes;rewrite H,check_loop;reflexivity. Qed.
Theorem emitted_stock {g} F m es cr : @StockRelease.written g F m es ->
  ByteRelease.fits (length es)->Forall ByteRelease.representable es->
  accepted_bytes (ByteRelease.file cr es)=true.
Proof. intros W F' R. pose proof (ByteRelease.read_written cr es F' R (proj2 (ByteRelease.written_scope _ _ _ W))) as H.
  rewrite (checks _ _ _ H),(written_library _ _ _ W).
  apply (proj2 (CompactRefinement.verify_encoded F)),(proj2 (StockRelease.checked _ _ _ W)).
Qed.
Print Assumptions one_entry.
Print Assumptions checks.
Print Assumptions emitted_stock.

Lemma shapes es lib : words (library_of es lib)<=words lib+8*length es /\
  all_citations (library_of es lib)=all_citations lib.
Proof. revert lib;induction es as [|e es IH];intro lib;[cbn;auto with arith|].
  change (library_of (e::es) lib) with (library_of es (append lib e)).
  destruct (IH (append lib e)) as [B E];destruct e as [[n| |a b]|j a b];
    cbn [append proof statement arrow words all_citations length_code citation_work size] in B,E;
    cbn [length];split;lia.
Qed.
Theorem stock_cost es : let m:=verify (library_of es empty_lib) in
  visits m<=8*(1+8*length es) /\ scratch m<=8*(1+8*length es) /\ retained m<=4*(1+8*length es).
Proof. cbn zeta;destruct (shapes es empty_lib) as [W C];cbn [words all_citations] in W,C.
  destruct (file_bounds (library_of es empty_lib)) as [T [S _]].
  pose proof (file_retained (library_of es empty_lib));lia. Qed.

(** The Wasm arena starts with 16 statement slots and doubles. A JVM
    ArrayList grows from ten by half its capacity. Count each old slot copied,
    including obsolete Wasm arrays that remain allocated in the arena. *)
Inductive storage := jvm | wasm.
Definition grow machine cap := match machine,cap with
| jvm,0=>10|wasm,0=>16|jvm,_=>cap+Nat.max 1 (cap/2)|wasm,_=>2*cap end.
Lemma growth machine cap : cap<grow machine cap /\ cap<=3*(grow machine cap-cap)
  /\ grow machine cap<=16+2*cap.
Proof. destruct machine,cap as [|c];cbn [grow];try lia.
  pose proof (Nat.div_mod (S c) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S c) 2 ltac:(lia));lia. Qed.
Fixpoint allocation machine n := match n with
| 0=>(0,0) | S i=>let '(cap,copied):=allocation machine i in
  if i=?cap then (grow machine cap,copied+i) else (cap,copied) end.
Theorem table_cost machine n : let '(cap,copied):=allocation machine n in
  n<=cap /\ cap<=16+2*n /\ copied<=3*cap.
Proof. induction n as [|i IH];[cbn;lia|]. cbn [allocation];destruct (allocation machine i) as [c k].
  destruct (Nat.eqb_spec i c);subst;pose proof (growth machine c);lia. Qed.
Print Assumptions stock_cost.
Print Assumptions table_cost.
