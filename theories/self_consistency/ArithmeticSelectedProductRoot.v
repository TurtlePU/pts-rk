(** Store a freshly inserted product as an actual lookup, with its two
    original formation grades, in the fixed source of an offset family.
    Its shifted components are chosen once for all deeper occurrences. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceWeakening ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypedInsertion ArithmeticSelectedDeclarationHead
 ArithmeticFreshProductGrades ArithmeticSelectedDeclarationTransport ArithmeticRankedLookupInterfaces ArithmeticShiftNodeView ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticGreedyClassifierGrades ArithmeticNormalizedProgram.
Module ArithmeticSelectedProductRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source.
Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation frame:=ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation shift F k u v:=(fact (S.shift_table F)(Succ (S.shift_bound F)) Shift [k;u;v]).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticFreshProductGrades.ren.
Local Abbreviation decl:=ArithmeticFreshProductGrades.decl.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Definition input Y p:=And (norm Y (p 0)(decl p))(And (sorted Y (p 0)(p 1)(decl p)(p 4)(p 5))(grades Y (p 0)(p 1)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9))).
Definition root F n D U V c cv a i b j:=And (lookup (base F) D Zero (pi U V))(And (sorted (base F) n D (pi U V) c cv)
 (And (grades (base F) n D U V a i b j)(ArithmeticTypedOffsetPrefix.state F n D Zero D))).
Lemma input_ren Y p f:rename_formula f (input Y p)=input (ArithmeticHereditaryNormalSetup.rename_parameters f Y)(ren f p).
Proof. unfold input,decl;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,sorted_rename,ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma root_ren F n D U V c cv a i b j f:rename_formula f (root F n D U V c cv a i b j)=root (O.rename_parameters f F)(rn f n)(rn f D)(rn f U)(rn f V)(rn f c)(rn f cv)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold root,lookup;cbn [rename_formula];rewrite fact_rename,sorted_rename,ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticTypedOffsetPrefix.state_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition local_input G F Y p (I:derives G (ArithmeticTypedSourceTransfer.includes Y (src F))) (T:derives G (input Y p)):derives G (input (src F) p).
Proof. apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ Y (src F) ArithmeticNormalizedProgram.Normal);[exact I|eapply and_left;exact T]|apply and_intro].
 - eapply ArithmeticGreedyClassifierGrades.lift_sort;[exact I|eapply and_left;eapply and_right;exact T].
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact I|do 2 eapply and_right;exact T].
Qed.
Definition at_parts G F O0 Y p z U V (M:derives G (frame F O0 Y)) (T:derives G (input Y p))
 (H:derives G (shift F Zero (decl p) z)) (E:derives G (Eq z (pi U V))) (A:derives G (shift F Zero (p 2) U)) (B:derives G (shift F (Succ Zero)(p 3) V)):
 derives G (root O0 (Succ(p 0))(ctx p) U V (p 4)(p 5)(p 6)(p 7)(p 8)(p 9)).
Proof.
 pose proof (and_left _ _ _ M) as ms;pose proof (and_left _ _ _ (and_right _ _ _ M)) as i;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as j;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as ofr.
 pose proof (local_input _ _ _ _ i T) as l;pose proof (and_left _ _ _ l) as N;pose proof (and_left _ _ _ (and_right _ _ _ l)) as srt.
 pose proof (ArithmeticSelectedDeclarationHead.lookup _ F _ _ _ _ _ _ ms (and_left _ _ _ srt) N (and_right _ _ _ srt) H) as loc.
 pose proof (ArithmeticTypedInsertion.construct _ F _ _ _ _ _ ms (and_left _ _ _ srt) N (and_right _ _ _ srt)) as ins.
 assert (look:derives G (lookup (dst F)(ctx p) Zero (pi U V))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact loc];repeat first [split|exact tt|apply eq_reflexivity|exact E]. }
 assert (ty:derives G (typing (dst F)(Succ(p 0))(ctx p)(pi U V)(sort (p 4)))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact loc];repeat first [split|exact tt|apply eq_reflexivity|exact E]. }
 apply and_intro;[exact (ArithmeticTypedSourceTransfer.numeric _ (dst F)(base O0) Lookup _ j look)|apply and_intro;[apply and_intro|apply and_intro]].
 - exact (ArithmeticTypedSourceTransfer.auxiliary _ (dst F)(base O0) ArithmeticNormalizedProgram.Typing _ j ty).
 - exact (ArithmeticTypedSourceTransfer.numeric _ (dst F)(base O0) Natural _ j (ArithmeticTypingShiftCarrier.old_fact _ F Natural _ ms (and_right _ _ _ srt))).
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact j|eapply ArithmeticFreshProductGrades.components;[exact ms|eapply and_left;exact ins|do 2 eapply and_right;exact l|exact A|exact B]].
 - eapply ArithmeticTypedOffsetPrefix.initial;[exact ofr|exact (ArithmeticTypedSourceTransfer.auxiliary _ (dst F)(base O0) ArithmeticNormalizedProgram.Wf _ j (and_right _ _ _ (and_right _ _ _ loc)))].
Qed.
Definition with_root G F p X:=forall J f U V,ext G J f->derives J (root (O.rename_parameters f F)(Succ(rn f (p 0)))(ctx (ren f p)) U V (rn f (p 4))(rn f (p 5))(rn f (p 6))(rn f (p 7))(rn f (p 8))(rn f (p 9)))->derives J (rename_formula f X).
Definition split_shift G F O0 Y p z X (M:derives G (frame F O0 Y)) (T:derives G (input Y p))
 (H:derives G (shift F Zero (decl p) z)) (go:with_root G O0 p X):derives G X.
Proof.
 pose proof (ArithmeticShiftNodeView.node_view _ ArithmeticBinaryConstructors.PiNode _ _ Zero (p 2)(p 3) z (S.shift_original _ _ (and_left _ _ _ M)) H) as parts.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact parts];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?J::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (S.shift_bound F) J);pose proof (here K J) as row end.
 pose (f:=fun i=>2+i). eapply (go _ f (Var 1)(Var 0) m).
 eapply (at_parts _ (S.rename_parameters f F)(O.rename_parameters f O0)(ArithmeticHereditaryNormalSetup.rename_parameters f Y)(ren f p)(rn f z)).
 - pose proof (m _ M) as h;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in h;exact h.
 - pose proof (m _ T) as h;rewrite input_ren in h;exact h.
 - pose proof (m _ H) as h;rewrite fact_rename in h;cbn [map] in h;unfold decl in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - eapply and_left;exact row.
 - eapply and_left;eapply and_right;exact row.
 - do 2 eapply and_right;exact row.
Qed.
Theorem initialize G F O0 Y p X (M:derives G (frame F O0 Y)) (T:derives G (input Y p)) (go:with_root G O0 p X):derives G X.
Proof.
 pose proof (local_input _ _ _ _ (and_left _ _ _ (and_right _ _ _ M)) T) as l.
 pose proof (and_left _ _ _ (and_right _ _ _ l)) as srt.
 eapply ex_elim;[exact (ArithmeticTypingShiftCarrier.subject_shift _ F _ _ _ _ Zero (and_left _ _ _ M) (zero _ _) (and_left _ _ _ srt))|].
 match goal with |-derives (?J::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G J) end.
 eapply (split_shift _ (S.rename_parameters Datatypes.S F)(O.rename_parameters Datatypes.S O0)(ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S Y)(ren Datatypes.S p)(Var 0)).
 - pose proof (m _ M) as h;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in h;exact h.
 - pose proof (m _ T) as h;rewrite input_ren in h;exact h.
 - do 2 eapply and_right;apply here.
 - intros J g U V mg h;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (go _ (fun i=>g(Datatypes.S i)) U V (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)).
   eapply (eq_rect _ (derives J) h);unfold ctx,decl,ren;repeat rewrite ArithmeticEquality.rename_term_comp.
   unfold O.rename_parameters;rewrite O.map_parameters_compose. f_equal;apply O.map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp.
Qed.
End ArithmeticSelectedProductRoot.
Print Assumptions ArithmeticSelectedProductRoot.initialize.
