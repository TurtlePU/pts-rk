(** A real greedy prefix beginning at the two normalized children can be
    appended to their original application path, with an independent model
    witnessing normality of the selected endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses ArithmeticSourceApplicationPrefix
 ArithmeticCommonStandardChain ArithmeticSourceSubstitutionGreedyReadback ArithmeticStandardChainSyntax ArithmeticFiniteSetActions ArithmeticTypedSourcePackets
 ArithmeticClauseFormula ArithmeticGreedyBoundedEndpoint ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses
 ArithmeticSeededGreedyReadback ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticNormalizedFacts ArithmeticConstructedStandardReadbackSyntax
 ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticNormalizedProgram.
Module ArithmeticSourceApplicationRawReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation app:=(binary TApp).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation nf C N n u:= (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [n;u]).
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation budget:=ArithmeticSeededGreedyReadback.budget.
Local Abbreviation package:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation site:=ArithmeticSourceApplicationPrefix.site.
Local Abbreviation model_at:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation seed:=ArithmeticGreedyBoundedEndpoint.seed.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition price P q J N n f x d g r:=budget q (site P) J N n (app f x) (Add d g) r.
Lemma price_ren P q J N n f x d g r h:rename_term h (price P q J N n f x d g r)=
 price (rename_parameters h P) (ren h q) (rename_term h J)(rename_term h N)(rename_term h n)(rename_term h f)(rename_term h x)(rename_term h d)(rename_term h g)(rename_term h r).
Proof. unfold price;rewrite ArithmeticSeededGreedyReadback.budget_ren,ArithmeticSourceApplicationPrefix.site_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition in_model G P q J T N C n f d F x g X u r (MP:derives G (conditions P)) (M:derives G (frame q))
 (df:derives G (read P n f d F)) (dx:derives G (read P n x g X)) (MJ:derives G (model J T (Succ J)))
 (MN:derives G (normal_model N T (Succ J) C (Succ N))) (U:derives G (nf C N n u)) (H:derives G (prefix (q 0)(q 5) n (app F X) u r)):
 derives G (package (price P q J N n f x d g r) n (app f x) u).
Proof.
 eapply (eliminate 4 _);[|exact (ArithmeticCommonStandardChain.construct G (site P))];unfold raise;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,price_ren,ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (ArithmeticFiniteSetActions.capacity (Succ(site P))) G A) as m;pose proof (here K A) as cm end.
 set (h:=fun i=>4+i);pose (P':=rename_parameters h P).
 assert (cm':derives _ (ArithmeticStandardChainSyntax.common (site P') (Var 3)(Var 2)(Var 1)(Var 0))) by (unfold P';rewrite <-ArithmeticSourceApplicationPrefix.site_ren;exact cm).
 eapply (ArithmeticSourceSubstitutionGreedyReadback.from_path _ (ren h q)(up 4 J)(up 4 T)(up 4 N)(up 4 C)
 (up 4 n)(app (up 4 f)(up 4 x))(app (up 4 F)(up 4 X))(up 4 u)(up 4 r)(site P')(Var 3)(Var 2)(Var 1)(Var 0)(Add(up 4 d)(up 4 g))).
 - carry m M ArithmeticParallelPassObservation.frame_rename.
 - exact cm'.
 - eapply (ArithmeticSourceApplicationPrefix.original _ P' _ _ (up 4 d) _ _ (up 4 g));[carry m MP conditions_rename|exact cm'|carry m df ArithmeticTypedSourcePackets.read_rename|carry m dx ArithmeticTypedSourcePackets.read_rename].
 - carry m MJ model_rename.
 - carry m MN ArithmeticNormalizedFacts.model_rename.
 - pose proof (m _ H) as z;rewrite ArithmeticLambdaWorkerProfile.prefix_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - carry m U ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition bound P q n f x d g u r:=let Z:=model_at (seed n u) Zero Zero Zero Zero in price P q (syntax_bound Z)(normal_bound Z) n f x d g r.
Lemma bound_ren P q n f x d g u r h:rename_term h (bound P q n f x d g u r)=
 bound (rename_parameters h P)(ren h q)(rename_term h n)(rename_term h f)(rename_term h x)(rename_term h d)(rename_term h g)(rename_term h u)(rename_term h r).
Proof. unfold bound;rewrite price_ren;unfold model_at;cbn [syntax_bound normal_bound];rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticGreedyBoundedEndpoint.seed_ren;reflexivity. Qed.
Theorem original G P q Z n f d F x g X u r (MP:derives G (conditions P)) (M:derives G (frame q)) (MZ:derives G (conditions Z))
 (df:derives G (read P n f d F)) (dx:derives G (read P n x g X)) (U:derives G (normal Z n u)) (H:derives G (prefix (q 0)(q 5) n (app F X) u r)):
 derives G (package (bound P q n f x d g u r) n (app f x) u).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (seed n u));intros K h A C J T m _ _ _ _ mm.
 rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bound_ren,ArithmeticBinaryConstructors.binary_rename;rewrite ArithmeticGreedyBoundedEndpoint.seed_ren in mm.
 pose (N:=model_at (seed (rename_term h n)(rename_term h u)) A C J T).
 eapply (in_model K (rename_parameters h P)(ren h q)(syntax_bound N) A (normal_bound N) C _ _ _ (rename_term h F) _ _ (rename_term h X));[carry m MP conditions_rename|carry m M ArithmeticParallelPassObservation.frame_rename|
 carry m df ArithmeticTypedSourcePackets.read_rename|carry m dx ArithmeticTypedSourcePackets.read_rename|exact (original_model _ _ mm)|exact (ArithmeticHereditaryNormalSetup.normal_model _ _ mm)| |].
 - exact (ArithmeticGreedyBoundedEndpoint.recover _ (rename_parameters h Z) _ _ A C J T ltac:(carry m MZ conditions_rename) ltac:(carry m U normal_rename) mm).
 - pose proof (m _ H) as z;rewrite ArithmeticLambdaWorkerProfile.prefix_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
Qed.
End ArithmeticSourceApplicationRawReadback.
Print Assumptions ArithmeticSourceApplicationRawReadback.original.
