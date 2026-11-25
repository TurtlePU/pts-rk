(** The two possible orders of the literal codomain and outer substitutions
    give the same raw term in EA. The independently observed argument, body
    and result readbacks then determine the new classifier readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNeutralSquarePackages ArithmeticElementarySubstitutionReadbackSyntax ArithmeticUniformSubstitutionReadback ArithmeticConstructedStandardReadbackSyntax
 ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
Module ArithmeticNeutralInterchangeSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticNeutralSquarePackages.act.
Local Abbreviation out:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation sub R W k a b s:=(fact R (Succ W) Substitute [k;a;b;s]).
Definition fill (p:fs) W R (i:nat):=match i with 3=>W|4=>R|_=>p i end.
Definition cost p W:=ArithmeticNeutralSquarePackages.cost (fill p (out W) Zero).
Lemma cost_ren p W g:rn g (cost p W)=cost (act g p)(rn g W).
Proof.
 unfold cost;rewrite ArithmeticNeutralSquarePackages.cost_ren;unfold ArithmeticNeutralSquarePackages.cost,ArithmeticElementarySubstitutionReadbackSyntax.limit,ArithmeticElementarySubstitutionReadbackSyntax.target,ArithmeticUniformSubstitutionReadback.target,ArithmeticUniformSubstitutionReadback.source,ArithmeticNeutralSquarePackages.fields;cbn [nth];unfold act,fill;cbn beta iota;rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename;reflexivity.
Qed.
Definition inputs p W R t a x lifted s:=And (model W R (Succ W))
 (And (fact R (Succ W) Scope [Succ (Succ (p 9));t]) (And (fact R (Succ W) Scope [Succ(p 9);a]) (And (fact R (Succ W) Scope [p 9;x])
 (And (sub R W Zero a t s)(And (sub R W Zero x s (p 14))(And (fact R (Succ W) Shift [Zero;x;lifted])
 (And (sub R W (Succ Zero) lifted t (p 10))(sub R W Zero x a (p 12))))))))).
Definition destination p W:=And (model (p 5)(p 6)(Succ(p 5))) (And (ArithmeticNormalizedFacts.model (p 7)(p 6)(Succ(p 5))(p 8)(Succ(p 7)))
 (And (Le (cost p W)(p 5))(Le (cost p W)(p 7)))).
Lemma destination_ren p W f:rename_formula f (destination p W)=destination (act f p)(rn f W).
Proof. unfold destination;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,cost_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac take m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Opaque model fact ArithmeticNormalizedFacts.model ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.iterate ArithmeticSubstitutionInterchangeModelBounds.output
 ArithmeticReadbackCommonChain.ArithmeticReadbackCommonChain.limit ArithmeticElementaryForwardCapacity.ArithmeticElementaryForwardCapacity.limit.
Lemma fill_same p R R' W : ArithmeticNeutralSquarePackages.cost (fill p W R) = ArithmeticNeutralSquarePackages.cost (fill p W R').
Proof. unfold ArithmeticNeutralSquarePackages.cost,ArithmeticElementarySubstitutionReadbackSyntax.limit,ArithmeticElementarySubstitutionReadbackSyntax.target,ArithmeticUniformSubstitutionReadback.target,ArithmeticUniformSubstitutionReadback.source,ArithmeticNeutralSquarePackages.fields;reflexivity. Qed.
Definition moved_pair G W R a b t (H:derives G (And (model (shift_term(out W)) R (Succ(shift_term(out W)))) (sub R (shift_term(out W)) Zero a b t))):derives G (And (model (out(rn S W)) R (Succ(out(rn S W)))) (sub R (out(rn S W)) Zero a b t)).
Proof. unfold shift_term in H;rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in H;exact H. Defined.
Theorem square G p W R t a x lifted s (I:derives G (inputs p W R t a x lifted s)) (Q:derives G (destination p W))
 (B:derives G (pkg (p 0)(Succ(p 9))(p 10)(p 11))) (A:derives G (pkg (p 1)(p 9)(p 12)(p 13))) (Z:derives G (pkg (p 2)(p 9)(p 14)(p 15))):
 derives G (ArithmeticNeutralSquarePackages.result p).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeConstruction.construct G W R (p 9) Zero Zero a x lifted t s (p 14)(p 10)(p 12) ltac:(get I)(reflexive _ _)(zero _ _) ltac:(get I) ltac:(get I) ltac:(get I) ltac:(get I) ltac:(get I) ltac:(get I) ltac:(get I) ltac:(get I)) as inter.
 eapply ex_elim;[exact inter|];match goal with |-derives (?U::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here J U)) as o end.
 unfold shift_formula;rewrite ArithmeticNeutralSquarePackages.result_ren.
 pose (p0:=fill (act S p) (out (rn S W))(Var 0)).
 match goal with |-derives ?ctx _=>change (derives ctx (ArithmeticNeutralSquarePackages.result p0)) end.
 eapply (ArithmeticNeutralSquarePackages.square _ p0).
 - pose proof (m _ Q) as q;rewrite destination_ren in q.
   pose proof (moved_pair _ W (Var 0)(shift_term(p 12))(shift_term(p 10))(shift_term(p 14)) o) as joined.
   unfold ArithmeticNeutralSquarePackages.source;apply and_intro.
   + exact (and_left _ _ _ joined).
   + apply and_intro.
     * exact (and_right _ _ _ joined).
     * unfold destination,cost in q;unfold p0;rewrite (fill_same _ (Var 0) Zero _);exact q.
 - take m B ArithmeticConstructedStandardReadbackSyntax.package_rename.
 - take m A ArithmeticConstructedStandardReadbackSyntax.package_rename.
 - take m Z ArithmeticConstructedStandardReadbackSyntax.package_rename.
Qed.
End ArithmeticNeutralInterchangeSquare.
Print Assumptions ArithmeticNeutralInterchangeSquare.square.
