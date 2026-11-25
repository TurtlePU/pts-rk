(** Read both real child replacements of a captured rank-zero application.
    Its actual high typing then supplies the hidden product and the dependent
    substitution row for those same two values. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryInversion ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyZeroProjection ArithmeticSourceModelWitnesses ArithmeticNormalizedApplicationOrigin
 ArithmeticSourceBetaApplicationParts ArithmeticTypedReplacementSyntax ArithmeticHereditaryNormalSyntax ArithmeticFusedCapturedMemory.
Module ArithmeticFusedTerminalOperands.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation app:= (binary TApp).
Local Abbreviation ren:=rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation op:=ArithmeticHereditaryProgram.slot.
Local Abbreviation rep:=ArithmeticHereditaryProgram.Replace.
Local Abbreviation ap:=ArithmeticHereditaryProgram.Apply.
Local Abbreviation rule:=ArithmeticHereditaryProgram.replace_application.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition images G K n E f u y goal (m:derives G (conditions K))
 (row:derives G (replaced K Zero n E (app f u) y))
 (go:forall J g F U,ext G J g -> derives J (Eq (rn g y) (app F U)) ->
    derives J (replaced (ren g K) Zero (rn g n) (rn g E) (rn g f) F) ->
    derives J (replaced (ren g K) Zero (rn g n) (rn g E) (rn g u) U) -> derives J (rename_formula g goal)):
 derives G goal.
Proof.
 pose (W:=worker_bound K);pose (T:=worker_table K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K)).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TApp W R d T (Succ W)
 Zero n E (ArithmeticTreeCodes.pair_term f u) y (worker_model _ _ m) row)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?h::?H) _=>
 pose (g:=fun i=>8+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 8 G W h);
 let hd:=constr:([Var 0;Var 1;Var 2;app (Var 3) (Var 4);Var 7]) in let xs:=constr:([Zero;n;E;app f u;y]) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument (h::H) rule R d T (Succ W) (op rep) hd xs) in
 pose proof (arg 0 eq_refl (here H h)) as er;pose proof (arg 1 eq_refl (here H h)) as en;
 pose proof (arg 2 eq_refl (here H h)) as ee;pose proof (arg 3 eq_refl (here H h)) as et;
 pose proof (arg 4 eq_refl (here H h)) as ev;
 let pr:=constr:(ArithmeticRelativeHornArguments.recursive_premise (h::H) rule R d T (Succ W) (ArithmeticHereditaryProgram.query rep xs)) in
 pose proof (pr 0 (op rep) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here H h)) as rf;
 pose proof (pr 1 (op rep) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here H h)) as ru;
 pose proof (pr 2 (op ap) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here H h)) as ra end.
 cbn [nth] in er,en,ee,et,ev;unfold up in et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et) as ef.
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et) as eu.
 pose proof (mv _ m) as mk;rewrite conditions_rename in mk.
 eapply (go _ g (Var 5) (Var 6) mv).
 - eapply (ArithmeticWorkerBodyZeroProjection.apply_zero _ _ _ _ _ (rn g n));[exact (worker_model _ _ mk)|].
   eapply ArithmeticFactTransport.transport;[|exact ra].
   repeat first [split|exact er|exact en|exact ev|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact rf].
   repeat first [split|exact er|exact en|exact ee|exact ef|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact ru].
   repeat first [split|exact er|exact en|exact ee|exact eu|apply eq_reflexivity|exact tt].
Defined.

(** The observer eliminates the original application row after the compact
    worker has determined its head and argument. *)
Definition high G J n D F U y V goal (m:derives G (conditions J))
 (typed:derives G (typing J n D y V)) (normal:derives G (ArithmeticHereditaryNormalSyntax.normal J n y))
 (shape:derives G (Eq y (app F U)))
 (go:forall H g A B ca av cb bv raw dc du,ext G H g ->
   derives H (ArithmeticNormalizedApplicationOrigin.parts (ren g J) (rn g n) (rn g D) (rn g F) (rn g U) (rn g V)
     A B ca av cb bv raw dc du) -> derives H (rename_formula g goal)):
 derives G goal.
Proof.
 eapply (ArithmeticNormalizedApplicationOrigin.observe G J n D F U V);[exact m| | |exact go].
 - eapply ArithmeticFactTransport.transport;[|exact typed];repeat first [split|exact shape|apply eq_reflexivity|exact tt].
 - exact (and_right _ _ _ (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ m normal shape)).
Defined.
Definition captured G O K J P Q m q clock k C n D E f u B b r y V goal
 (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (answer:derives G (ArithmeticFusedCapturedMemory.answer_point O K J P Q m q clock k C n D E (app f u) B b r y V))
 (go:forall H g F U,ext G H g -> derives H (Eq (rn g y) (app F U)) ->
   derives H (replaced (ren g K) Zero (rn g n) (rn g E) (rn g f) F) ->
   derives H (replaced (ren g K) Zero (rn g n) (rn g E) (rn g u) U) ->
   forall L h A0 B0 ca av cb bv raw dc du,ext H L h ->
   derives L (ArithmeticNormalizedApplicationOrigin.parts (ren h (ren g J)) (rn h (rn g n)) (rn h (rn g D))
      (rn h F) (rn h U) (rn h (rn g V)) A0 B0 ca av cb bv raw dc du) ->
   derives L (rename_formula h (rename_formula g goal))) : derives G goal.
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ answer))) as outputs.
 assert (ty:derives G (typing J n D y V)) by (field outputs).
 assert (nf:derives G (ArithmeticHereditaryNormalSyntax.normal J n y)) by (field outputs).
 eapply (images G K n E f u y);[exact mk|field outputs|].
 intros H g F U mv shape rf ru.
 eapply (high H (ren g J) (rn g n) (rn g D) F U (rn g y) (rn g V));[| | |exact shape|exact (go H g F U mv shape rf ru)].
 all: first [let t:=fresh in pose proof (mv _ mj) as t;rewrite conditions_rename in t;exact t|
             let t:=fresh in pose proof (mv _ ty) as t;rewrite typing_rename in t;exact t|
             let t:=fresh in pose proof (mv _ nf) as t;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in t;exact t].
Defined.
End ArithmeticFusedTerminalOperands.
Print Assumptions ArithmeticFusedTerminalOperands.captured.
