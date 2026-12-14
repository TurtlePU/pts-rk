(** The computed dependent application and a guarded certificate for its
    next use share the exact output witnesses of the same zero worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroFrameActions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFusedBinderAssembly ArithmeticFusedWorkerStep ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses ArithmeticFusedReturnedOrigin ArithmeticFusedFlatOrigin ArithmeticFusedFlatFuture ArithmeticFusedFlatPair
 ArithmeticJointApplicationAssembly ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedFlatCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation mvf:=ArithmeticFusedFlatPair.move.
Local Abbreviation frame:=ArithmeticFusedReturnedOrigin.frame.
Local Abbreviation value:=ArithmeticFusedWorkerStep.value.
Local Abbreviation accepts:=ArithmeticFusedFlatOrigin.accepts.
Local Abbreviation answer:=ArithmeticFusedFlatFuture.answer.
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition source O (f:nat->term) c j:=And (typing O (Succ(f 0))(f 1)(f 10)(f 11)) (And (nf O (Succ(f 0))(f 10))
 (And (typing O (Succ(f 0))(f 1)(f 11)(sort c)) (grd O c j))).
Definition cover Q N B (f:nat->term) ann:=And (conditions N) (And (Le (syntax_bound Q)(syntax_bound N)) (And (Le (normal_bound Q)(normal_bound N))
 (Le (ArithmeticFusedWorkerStep.app Zero (f 2) ann (f 12)(f 6) B)(worker_bound N)))).
Lemma source_ren O f c j g:rename_formula g (source O f c j)=source (rename_parameters g O)(mvf g f)(rn g c)(rn g j).
Proof. unfold source,grd;cbn [rename_formula];rewrite !typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma cover_ren Q N B f ann g:rename_formula g (cover Q N B f ann)=cover (rename_parameters g Q)(rename_parameters g N)(rn g B)(mvf g f)(rn g ann).
Proof. unfold cover,ArithmeticFusedWorkerStep.app,ArithmeticHereditaryProgram.query;cbn [rename_formula];rewrite conditions_rename,ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition validated O F N (f:nat->term) ann j x V:=And (answer F N f x V) (And (value N Zero (f 2)(f 3) ann (f 12)(f 13)(f 6) x V)
 (accepts O (destination F) (Succ(f 0))(f 1)(f 2)(f 3)(f 10)(f 11) j x V)).
Definition result O F N f ann j:=exists_block 2 (width F) (validated (up_parameters 2 O)(up_family 2 F)(up_parameters 2 N)(mvf (fun i=>2+i) f)(up 2 ann)(up 2 j)(Var 1)(Var 0)).
Definition point G O S w v N f ann c j x V (F:=layout O S w) (H:frame G O S w v (Succ(f 0))(f 1))
 (d1:v 12=f 2) (d2:v 13=f 3) (d3:v 14=ext (f 4)(f 6))
 (D:derives G (source O f c j)) (B:derives G (cover (destination F) N (width F) f ann)) (X:derives G (Le x (width F)))
 (A:derives G (answer F N f x V)):derives G (validated O F N f ann j x V).
Proof.
 pose proof (ArithmeticFusedReturnedOrigin.models H destination_model) as mq.
 pose proof (and_left _ _ _ B) as mn. pose proof (and_left _ _ _ A) as p;pose proof (and_right _ _ _ A) as calls.
 assert (ty:derives G (typing (destination F) (f 2)(f 3) x V)) by (get p).
 assert (no:derives G (nf (destination F) (f 2) x)) by (get p).
 apply and_intro;[exact A|apply and_intro].
 - unfold value;apply and_intro;[get calls|apply and_intro;[get calls|apply and_intro]].
   + eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ mn)|get calls|];eapply transitive;[exact (ArithmeticFusedWorkerStep.app_monotone _ _ _ _ _ _ _ _ X)|get B].
   + apply and_intro;[eapply (ArithmeticJointApplicationAssembly.normal_fact G (destination F) N ArithmeticNormalizedProgram.Typing [f 2;f 3;x;V])|eapply (ArithmeticJointApplicationAssembly.normal_fact G (destination F) N ArithmeticNormalizedProgram.Normal [f 2;x])];
     first [assumption|get B].
 - pose proof (ArithmeticFusedFlatOrigin.offers G O S w v (Succ(f 0))(f 1)(f 10)(f 11) c j x V H) as use.
   rewrite d1,d2,d3 in use;apply use. unfold ArithmeticFusedFlatOrigin.data;do 7 (apply and_intro;[first [get D|get p]|]);exact no.
Qed.
Theorem complete G O S w v N f ann c j (F:=layout O S w) (H:frame G O S w v (Succ(f 0))(f 1))
 (d1:v 12=f 2) (d2:v 13=f 3) (d3:v 14=ext (f 4)(f 6))
 (D:derives G (source O f c j)) (B:derives G (cover (destination F) N (width F) f ann))
 (A:derives G (ArithmeticFusedFlatFuture.out F N f)):derives G (result O F N f ann j).
Proof.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2 (width F));[|exact A].
 match goal with |-derives (?A0::?ctx) _=>pose (g:=fun i=>2+i);pose (K:=A0::ctx);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (width F) G A0);pose proof (here ctx A0) as a end.
 pose proof (layout_ren O S w g) as lay;fold F in lay.
 change (derives K (validated (rename_parameters g O)(rename_family g F)(rename_parameters g N)(mvf g f)(rn g ann)(rn g j)(Var 1)(Var 0))).
 change (derives K (answer (rename_family g F)(rename_parameters g N)(mvf g f)(Var 1)(Var 0))) in a.
 rewrite lay in a|-*. pose (F1:=layout (rename_parameters g O)(rename_parameters g S)(mvf g w)).
 eapply (point K (rename_parameters g O)(rename_parameters g S)(mvf g w)(mvf g v)(rename_parameters g N)(mvf g f)(rn g ann)(rn g c)(rn g j)(Var 1)(Var 0)).
 - exact (ArithmeticFusedReturnedOrigin.transfer _ _ _ mv _ _ _ _ _ _ H).
 - exact (f_equal (rn g) d1).
 - exact (f_equal (rn g) d2).
 - unfold mvf;rewrite d3,ArithmeticBinaryConstructors.binary_rename;reflexivity.
 - pose proof (mv _ D) as d;rewrite source_ren in d;exact d.
 - pose proof (mv _ B) as b;rewrite cover_ren in b.
   change (derives K (cover (destination F1)(rename_parameters g N)(width F1)(mvf g f)(rn g ann)));unfold F1;unfold mvf;rewrite <-lay. change (derives K (cover (rename_parameters g (destination F))(rename_parameters g N)(width (rename_family g F))(mvf g f)(rn g ann))).
   rewrite <-ArithmeticFusedZeroFrameActions.width_ren;exact b.
 - change (derives K (Le (Var 1)(width F1)));unfold F1;unfold mvf;rewrite <-lay;rewrite <-ArithmeticFusedZeroFrameActions.width_ren;apply under;
   exact (ArithmeticClauseAssignments.variable_bound 2 (width F) G 1 ltac:(lia)).
 - exact a.
Qed.
End ArithmeticFusedFlatCall.
Print Assumptions ArithmeticFusedFlatCall.complete.
