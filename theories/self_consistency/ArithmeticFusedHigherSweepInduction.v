(** One sweep respects arbitrary-cutoff raw substitution by an argument
    which already reaches its normal result in that sweep. The induction
    runs on the scoped original body and lifts both real inputs at binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticParallelPassObservation
 ArithmeticParallelPassNodeAgreement ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryNormalSyntax ArithmeticSuperdevelopmentSubstitutionBeta
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionIdentityInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax
 ArithmeticSuperdevelopmentSubstitutionActionNodes ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionArgumentAction
 ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView ArithmeticFusedHigherSweepModels
 ArithmeticFusedHigherSweepSyntax ArithmeticFusedHigherSweepNode.
Module ArithmeticFusedHigherSweepInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFusedHigherSweepSyntax.ArithmeticFusedHigherSweepSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation settings:=ArithmeticFusedHigherSweepModels.settings. Local Abbreviation graph:=ArithmeticFusedHigherSweepModels.graph.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation raw:=ArithmeticSuperdevelopmentSubstitutionActionSyntax.raw.
Local Abbreviation inputs:=ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs. Local Abbreviation sc:=ArithmeticSuperdevelopmentSubstitutionActionSyntax.sc.
Local Abbreviation arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry. Local Abbreviation edge:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge.
Local Abbreviation point:=ArithmeticSubstitutionNodeView.point. Local Abbreviation link:=ArithmeticSubstitutionBinaryConstructors.link.
Local Abbreviation pair:=ArithmeticFusedHigherSweepNode.paired.
Local Abbreviation raw_model:=ArithmeticSuperdevelopmentSubstitutionActionModels.raw_model.
Definition right_child G (p:nat->term) mode m n k x y v w b B D (F:settings G p)
 (J:derives G (Eq m (Succ n))) (I:derives G (Le k n)) (N:derives G (Le n (p 13)))
 (S:derives G (sc p (next mode m) b)) (cash:derives G (Le (Add (next mode n)b)(p 13)))
 (X:derives G (arg p n x))(Y:derives G (arg p n y))(E:derives G (edge p n x y))(norm:derives G (nf (normal p)n y))
 (A:derives G (link mode (p 7)(Succ(p 6))x v))(C:derives G (link mode (p 7)(Succ(p 6))y w))
 (L:derives G (raw p (next mode k)v b B))(R:derives G (raw p (next mode k)w b D))(H:derives G (row p (next mode m)b b)):
 pair G (left p)(right p)(next mode n)B D.
Proof.
 pose (room:=ArithmeticSuperdevelopmentSubstitutionActionModels.seed_room (graph F)).
 pose (bn:=transitive G _ _ _ N room).
 destruct mode;cbn [next] in *.
 1,2:pose (P:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.binder G p n x y v w (ArithmeticSuperdevelopmentSubstitutionActionModels.arguments (graph F)) N bn X Y E A C);
 eapply (ArithmeticFusedHigherSweepNode.from_row G p (Succ m)b b (Succ n)(Succ k)v w B D H);
 [repeat first [exact (successor _ _ _ J)|exact (ArithmeticSuccessorDeductions.successor_monotone _ _ _ I)|exact cash|exact S|
    exact (and_left _ _ _ P)|exact (and_left _ _ _ (and_right _ _ _ P))|exact (and_right _ _ _ (and_right _ _ _ P))|exact L|exact R|apply and_intro]|
  exact (ArithmeticFusedHigherSweepModels.shifted G p n y w F bn norm C)].
 eapply (ArithmeticFusedHigherSweepNode.from_row G p m b b n k x y B D H);[|exact norm].
 repeat first [exact J|exact I|exact cash|exact S|exact X|exact Y|exact E|
 exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.replace_argument G p k v x b B (symmetry _ _ _ A)L)|
 exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.replace_argument G p k w y b D (symmetry _ _ _ C)R)|apply and_intro].
Defined.
Record data G p mode m n k x y a b l r z w:Type:=Data {
 frame:settings G p; premise:derives G (inputs p m (binary (tag mode)a b)(binary (tag mode)a b)n k x y l r);
 terminal:derives G (nf (normal p)n y); before_left:derives G (row p m a a);before_right:derives G (row p (next mode m)b b);
 left_sweep:derives G (obs (left p)n l z); right_sweep:derives G (obs (right p)n r w) }.
Arguments frame {G p mode m n k x y a b l r z w} _.
Arguments premise {G p mode m n k x y a b l r z w} _.
Lemma row_ren p m t u f : rename_formula f (row p m t u)=row (ren f p)(rn f m)(rn f t)(rn f u).
Proof. apply (ArithmeticSuperdevelopmentSubstitutionInduction.test_rename claim). Qed.
Local Ltac send f h:=let E:=fresh in pose proof (f _ h) as E;
 first [rewrite ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs_rename in E|rewrite ArithmeticHereditaryNormalSyntax.normal_rename in E|
 rewrite row_ren in E|rewrite ArithmeticParallelPassObservation.obs_rename in E|rewrite ArithmeticSubstitutionNodeView.point_rename in E];rewrite ?binary_rename,?next_rename in E;exact E.
Definition lift G p mode m n k x y a b l r z w K f (h:mv G K f)(P:data G p mode m n k x y a b l r z w):
 data K (ren f p)mode (rn f m)(rn f n)(rn f k)(rn f x)(rn f y)(rn f a)(rn f b)(rn f l)(rn f r)(rn f z)(rn f w).
Proof. destruct P as [F U N A B L R];constructor;[exact (ArithmeticFusedHigherSweepModels.lift G p K f h (ren f p)(fun _=>eq_refl) F)|send h U|send h N|send h A|send h B|send h L|send h R]. Defined.
Definition join G p mode m n k x y a b l r z w A B v C D u (P:data G p mode m n k x y a b l r z w)
 (H:derives G (point mode (p 7)(Succ(p 6))k x a b l A B v))(K:derives G (point mode (p 7)(Succ(p 6))k y a b r C D u)):derives G (Eq z w).
Proof.
 destruct P as [F U normal0 hL hR oa ob];ArithmeticSuperdevelopmentSubstitutionActionNodes.split_input U hJ hI hS hScoped hX hY hE hSL hSR.
 pose (hT:=ArithmeticScopeViews.node_children G mode (p 4)(p 5) m a b (ArithmeticSuperdevelopmentSubstitutionActionModels.scope_model G p (graph F))hScoped).
 assert (N:derives G (Le n (p 13))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact hS]).
 eapply (ArithmeticFusedHigherSweepNode.node G mode (left p)(right p)n A B C D z w).
 - exact (ArithmeticFusedHigherSweepModels.first F).
 - exact (ArithmeticFusedHigherSweepModels.second F).
 - eapply ArithmeticParallelPassNodeAgreement.input;[exact (and_left _ _ _ H)|exact oa].
 - eapply ArithmeticParallelPassNodeAgreement.input;[exact (and_left _ _ _ K)|exact ob].
 - eapply (ArithmeticFusedHigherSweepNode.from_row G p m a a n k x y A C hL);[|exact normal0].
   repeat first [exact hJ|exact hI|exact (ArithmeticSuperdevelopmentSubstitutionActionNodes.left_price G p mode n a b hS)|exact (and_left _ _ _ hT)|exact hX|exact hY|exact hE|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ K)))|apply and_intro].
 - exact (right_child G p mode m n k x y v u b B D F hJ hI N (and_right _ _ _ hT)(ArithmeticSuperdevelopmentSubstitutionActionNodes.right_price G p mode n a b hS) hX hY hE normal0 (and_left _ _ _ (and_right _ _ _ H))(and_left _ _ _ (and_right _ _ _ K))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ K)))hR).
Defined.
Definition right_view G p mode m n k x y a b l r z w A B v (P:data G p mode m n k x y a b l r z w)
 (H:derives G (point mode (p 7)(Succ(p 6))k x a b l A B v)):derives G (Eq z w).
Proof.
 pose proof (premise P) as h;ArithmeticSuperdevelopmentSubstitutionActionNodes.split_input h hJ hI hS hT hX hY hE hL hR.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node G mode (p 6)(p 7) k y a b r);[exact (raw_model G p (graph (frame P)))|exact hR|].
 intros J f carry C D u view;cbn [rename_formula];eapply join;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ J f carry P)|send carry H|exact view].
Defined.
Definition complete G p mode m n k x y a b l r z w (P:data G p mode m n k x y a b l r z w):derives G (Eq z w).
Proof.
 pose proof (premise P) as h;ArithmeticSuperdevelopmentSubstitutionActionNodes.split_input h hJ hI hS hT hX hY hE hL hR.
 eapply (ArithmeticSuperdevelopmentSubstitutionBeta.open_node G mode (p 6)(p 7)k x a b l);[exact (raw_model G p (graph (frame P)))|exact hL|].
 intros J f carry A B v view;cbn [rename_formula];eapply right_view;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ J f carry P)|exact view].
Defined.
Definition nodes G p mode m a b (F:settings G p)(L:derives G (row p m a a))(R:derives G (row p (next mode m)b b)):derives G (row p m (binary (tag mode)a b)(binary (tag mode)a b)).
Proof. apply build;intros K f z n k x y l r u v H N A B;rewrite !binary_rename in H;eapply complete;constructor;
 [exact (ArithmeticFusedHigherSweepModels.lift G p K f z (ren f p)(fun _=>eq_refl)F)|exact H|exact N|send z L|send z R|exact A|exact B]. Defined.
Theorem row_scoped G p m t (F:settings G p)(scope:derives G (sc p m t)):derives G (row p m t t).
Proof.
 eapply (ArithmeticSuperdevelopmentSubstitutionIdentityInduction.on_scoped G claim p m t);[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.scope_model G p (graph F))|exact scope|].
 intros K f mv1 q eq s n a b ch;pose (ff:=ArithmeticFusedHigherSweepModels.lift G p K f mv1 q eq F).
 destruct s as [var|o];[exact (ArithmeticFusedHigherSweepModels.leaves K q n a var ff)|destruct ch as [L R];exact (nodes K q o n a b ff L R)].
Qed.
Theorem agree G p m t n k x y a b z w (F:settings G p)(I:derives G (inputs p m t t n k x y a b))
 (N:derives G (nf (normal p)n y))(A:derives G (obs (left p)n a z))(B:derives G (obs (right p)n b w)):derives G (Eq z w).
Proof. eapply (use G p m t t n k x y a b z w);[exact (row_scoped G p m t F (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ I)))))|exact I|exact N|exact A|exact B]. Qed.
End ArithmeticFusedHigherSweepInduction.
Print Assumptions ArithmeticFusedHigherSweepInduction.agree.
