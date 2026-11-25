(** Three independently recovered readbacks feed the dependent application
    square. Intermediate tables and scripts are opened in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticNeutralClassifierReadback ArithmeticConstructedStandardReadbackSyntax ArithmeticReadbackCommonChain
 ArithmeticElementarySubstitutionReadbackSyntax ArithmeticUniformSubstitutionReadback ArithmeticTermTowerBounds.
Module ArithmeticNeutralSquarePackages.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Definition act f (p:fs) i:=rn f (p i).
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation pt:=ArithmeticConstructedStandardReadbackSyntax.point.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation receipt:=ArithmeticNeutralClassifierReadback.receipt.
Local Abbreviation raw W R a b s:=(fact R (Succ W) Substitute [Zero;a;b;s]).
Local Opaque model fact ArithmeticNormalizedFacts.model ArithmeticTermTowerBounds.iterate.
(** Input fields: three standard readback budgets, the raw substitution
    model, the destination models, then depth and the three pairs of terms. *)
Definition fields (p:fs) bR bN bh aR aN ah zR zN zh i:=nth i
 [sx(p 0);nx(p 0);bR;bN;sx(p 1);nx(p 1);aR;aN;sx(p 2);nx(p 2);zR;zN;
  p 3;p 4;p 9;p 10;p 11;bh;p 12;p 13;ah;p 14;p 15;zh;p 5;p 6;p 7;p 8] Zero.
Definition cost (p:fs):=ArithmeticElementarySubstitutionReadbackSyntax.limit (fields p Zero Zero Zero Zero Zero Zero Zero Zero Zero).
Definition source (p:fs):=And (model (p 3)(p 4)(Succ(p 3))) (And (raw (p 3)(p 4)(p 12)(p 10)(p 14))
 (And (model (p 5)(p 6)(Succ(p 5))) (And (ArithmeticNormalizedFacts.model (p 7)(p 6)(Succ(p 5))(p 8)(Succ(p 7)))
 (And (Le (cost p)(p 5))(Le (cost p)(p 7)))))).
Definition result (p:fs):=receipt (p 5)(p 6)(p 7)(p 8)(p 9)(p 13)(p 11)(p 15).
Lemma result_ren p f:rename_formula f (result p)=result (act f p).
Proof. unfold result;rewrite ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.
Lemma cost_ren p f:rn f (cost p)=cost (act f p).
Proof. unfold cost;rewrite ArithmeticElementarySubstitutionReadbackSyntax.limit_rename.
 unfold ArithmeticElementarySubstitutionReadbackSyntax.limit,ArithmeticElementarySubstitutionReadbackSyntax.target,ArithmeticUniformSubstitutionReadback.target,ArithmeticUniformSubstitutionReadback.source,fields;cbn [nth];rewrite !ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,!ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename;reflexivity. Qed.
Lemma source_ren p f:rename_formula f (source p)=source (act f p).
Proof. unfold source;cbn [rename_formula];rewrite !model_rename,ArithmeticNormalizedFacts.model_rename,fact_rename,cost_ren;reflexivity. Qed.
Definition open_one G B n a b X (H:derives G (pkg B n a b))
 (go:forall J f R N s,ext G J f->derives J (pt (rn f B)(rn f n)(rn f a)(rn f b) R N s)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise.
 match goal with |-derives (?A::?K) _=>exact (go _ (fun i=>3+i)(Var 2)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 3 G (ArithmeticConstructedStandardReadbackSyntax.storage B) A) (here K A)) end.
Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac take m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition from_points G p bR bN bh aR aN ah zR zN zh (S:derives G (source p))
 (B:derives G (pt (p 0)(Succ(p 9))(p 10)(p 11) bR bN bh)) (A:derives G (pt (p 1)(p 9)(p 12)(p 13) aR aN ah)) (Z:derives G (pt (p 2)(p 9)(p 14)(p 15) zR zN zh)):derives G (result p).
Proof.
 pose (f:=fields p bR bN bh aR aN ah zR zN zh).
 eapply (ArithmeticNeutralClassifierReadback.square G f).
 unfold ArithmeticElementarySubstitutionReadbackSyntax.inputs;apply and_intro;[exact B|apply and_intro;[exact A|apply and_intro;[exact Z|apply and_intro;[get S|apply and_intro;[get S|]]]]].
 unfold ArithmeticElementarySubstitutionReadbackSyntax.destination;apply and_intro;[get S|apply and_intro;[get S|apply and_intro;get S]].
Qed.
Definition with_raw G p bR bN bh aR aN ah (S:derives G (source p))
 (B:derives G (pt (p 0)(Succ(p 9))(p 10)(p 11) bR bN bh)) (A:derives G (pt (p 1)(p 9)(p 12)(p 13) aR aN ah)) (Z:derives G (pkg (p 2)(p 9)(p 14)(p 15))):derives G (result p).
Proof.
 eapply open_one;[exact Z|];intros J f R N h m z;rewrite result_ren.
 eapply (from_points J (act f p) (rn f bR)(rn f bN)(rn f bh)(rn f aR)(rn f aN)(rn f ah) R N h);[take m S source_ren|take m B ArithmeticConstructedStandardReadbackSyntax.point_rename|take m A ArithmeticConstructedStandardReadbackSyntax.point_rename|exact z].
Qed.
Definition with_arg G p bR bN bh (S:derives G (source p))
 (B:derives G (pt (p 0)(Succ(p 9))(p 10)(p 11) bR bN bh)) (A:derives G (pkg (p 1)(p 9)(p 12)(p 13))) (Z:derives G (pkg (p 2)(p 9)(p 14)(p 15))):derives G (result p).
Proof.
 eapply open_one;[exact A|];intros J f R N h m a;rewrite result_ren.
 eapply (with_raw J (act f p)(rn f bR)(rn f bN)(rn f bh) R N h);[take m S source_ren|take m B ArithmeticConstructedStandardReadbackSyntax.point_rename|exact a|take m Z ArithmeticConstructedStandardReadbackSyntax.package_rename].
Qed.
Theorem square G p (S:derives G (source p))(B:derives G (pkg (p 0)(Succ(p 9))(p 10)(p 11))) (A:derives G (pkg (p 1)(p 9)(p 12)(p 13))) (Z:derives G (pkg (p 2)(p 9)(p 14)(p 15))):derives G (result p).
Proof.
 eapply open_one;[exact B|];intros J f R N h m b;rewrite result_ren.
 eapply (with_arg J (act f p) R N h);[take m S source_ren|exact b|take m A ArithmeticConstructedStandardReadbackSyntax.package_rename|take m Z ArithmeticConstructedStandardReadbackSyntax.package_rename].
Qed.
End ArithmeticNeutralSquarePackages.
Print Assumptions ArithmeticNeutralSquarePackages.square.
