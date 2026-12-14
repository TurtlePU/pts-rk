(** Weakening at the literal output of head or tail lookup.  The old chosen
    proof of formation determines the universe; its physical height is used. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticLookupScope
 ArithmeticLookupFunctionality ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticCallArguments ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From SourceInduction Require OriginalPackets.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptArithmeticElaboration Require SourceGrade.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptStandaloneWeak Require Input Prepare Site.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Local Abbreviation phase:=Workspace.price.
Local Abbreviation sort:= (unary TSort).
Local Abbreviation ext:=(binary GExtend).

Lemma tail_shift G W R D C i X Y(raw:derives G(model W R(Succ W)))
 (old:derives G(row W R Lookup[D;i;X]))(new:derives G(row W R Lookup[ext D C;Succ i;Y])):
 derives G(row W R Shift[Zero;X;Y]).
Proof.
 eapply(VariableContext.tail_type G W R D C i Y _ raw new);intros J f m t look raised.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ old)as prev;rewrite fact_rename in prev.
 rewrite fact_rename;exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _
 (eq_reflexivity _ _)(ArithmeticLookupFunctionality.lookup_unique _ _ _ _ _ _ _ dst look prev)(eq_reflexivity _ _)raised).
Qed.

Definition result W V a Y:=Prepare.finish(phase W)V(Input.outputs a Y(a 10)).
Lemma moved W V a Y f:rename_formula f(result W V a Y)=result(rn f W)(rn f V)(act f a)(rn f Y).
Proof. unfold result;rewrite Prepare.moved;reflexivity. Qed.

Lemma scoped_room G W:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(phase W)).
Proof. exact(Workspace.pay G(invoke Scope[Var 0;Var 0])(fun _=>W) W ltac:(vm_compute;lia)(fun _=>reflexive _ _)). Qed.
Lemma sort_rows G W S n g i (P:=phase W)(raw:derives G(model P S(Succ P)))
 (nv:derives G(Le n W))(gv:derives G(Le g W))(num:derives G(row P S Natural[g;i])):
 (derives G(row P S Scope[n;sort g])*derives G(row P S Shift[Zero;sort g;sort g]))%type.
Proof.
 pose(a:=fun j:nat=>match j with 0=>n|_=>g end).
 assert(fit:Workspace.small G a W)by(intros [|j];[exact nv|exact gv]).
 split.
 - exact(ArithmeticScopeConstructors.leaf G false P S n g i raw num(eq_reflexivity _ _)
  (Workspace.pay G(invoke Scope[Var 0;sort(Var 1)])a W ltac:(vm_compute;lia)fit)).
 - exact(ArithmeticShiftConstructors.copy G false P S Zero g i raw num(eq_reflexivity _ _)
  (Workspace.pay G(invoke Shift[Zero;sort(Var 1);sort(Var 1)])a W ltac:(vm_compute;lia)fit)).
Qed.

Lemma install G W R V H S a Y g (P:=phase W)(classifier:a 10=sort g)(D:Input.source G W R V H a)
 (raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))(dst:derives G(model P S(Succ P)))
 (sc:derives G(row P S Scope[a 2;a 9]))(shift:derives G(row W R Shift[Zero;a 9;Y])): derives G(result W V a Y).
Proof.
 pose proof(Input.chosen D)as typing;unfold Site.orig in typing;rewrite classifier in typing.
 pose(fee:=scoped_room G W).
 pose(gr:=CutCodomain.payload _ _ _(snd(CutCodomain.label_fields _ _ _ _ _ _ _ _ typing))).
 pose(nfit:=Workspace.field _ _ _ _ _ 1(Input.number D)).
 eapply ex_elim;[exact(SourceGrade.from_formation _ _ _ _ _ _ _ _ _ _ raw dst fee typing)|].
 unfold shift_formula;rewrite moved.
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(num:=and_right _ _ _(here J A))end.
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ dst)as new;rewrite model_rename in new.
 pose proof(m _ md)as height;rewrite Depth.model_ren in height.
 pose proof(m _ shift)as sh;rewrite fact_rename in sh.
 pose proof(m _ sc)as sub;rewrite fact_rename in sub.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 pose(sr:=sort_rows _ _ _ _ _ _ new (m _ nfit)(m _ gr)num).
 match goal with |-derives ?J _=>pose(rise:=ArithmeticTermTowerBounds.increasing 256 J (rn Datatypes.S W))end.
 apply(Prepare.from_shifts _ _ _ _ _ _ new height).
 apply(Input.with_rows _ _ _ _ _ _ _ _ _ _ E old new rise).
 - exact sub.
 - match goal with |-derives ?J _=>change(derives J (row (phase(rn Datatypes.S W))(rn Datatypes.S S) Scope[rn Datatypes.S(a 2);rn Datatypes.S(a 10)]))end;rewrite classifier;exact(fst sr).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ rise old new sh).
 - match goal with |-derives ?J _=>change(derives J (row (phase(rn Datatypes.S W))(rn Datatypes.S S) Shift[Zero;rn Datatypes.S(a 10);rn Datatypes.S(a 10)]))end;rewrite classifier;exact(snd sr).
Qed.

Definition at_sort (a:env) t g :env:=fun i=>match i with 9=>t|10=>sort g|_=>a i end.
Theorem newest G W R V H a g Y (b:=at_sort a(a 4)g)
 (D:Input.source G W R V H b)(raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (look:derives G(row W R Lookup[ext(a 1)(a 4);Zero;Y])): derives G(result W V b Y).
Proof.
 pose(sh:=VariableContext.head_type G W R(a 1)(a 4)Y raw look).
 eapply(OriginalPackets.at_model G(phase W));intros J f S m bound dst;rewrite moved.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ md)as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ sh)as raised;rewrite fact_rename in raised.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 eapply(install _ _ _ _ _ _ _ _ (rn f g)eq_refl E src dim dst _ raised).
 Unshelve. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)src dst(Input.annotation E)).
Qed.
Theorem older G W R V H a i X Y g (b:=at_sort a X g)
 (D:Input.source G W R V H b)(raw:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))
 (old:derives G(row W R Lookup[a 1;i;X]))(look:derives G(row W R Lookup[ext(a 1)(a 4);Succ i;Y])):
 derives G(result W V b Y).
Proof.
 pose(sh:=tail_shift G W R(a 1)(a 4)i X Y raw old look).
 eapply(OriginalPackets.at_model G(phase W));intros J f S m bound dst;rewrite moved.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ md)as dim;rewrite Depth.model_ren in dim.
 pose proof(m _ sh)as raised;rewrite fact_rename in raised.
 pose proof(m _ old)as prev;rewrite fact_rename in prev.
 pose(E:=Input.move _ _ _ _ _ _ _ _ m D).
 exact(install _ _ _ _ _ _ _ _ (rn f g)eq_refl E src dim dst
   (ArithmeticLookupScope.scope_lookup _ _ _ _ _ _ _ _ _ (scoped_room _ _)src dst(Input.context E)prev)raised).
Qed.
Print Assumptions newest.
Print Assumptions older.
