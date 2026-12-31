;;; four-color-degenerate.el --- A pure TEL proof of the 4-colour theorem for 3-degenerate graphs -*- lexical-binding: t; -*-

;; The full Four Colour Theorem says every finite planar graph is
;; 4-colourable.  This file does NOT prove that theorem.  A complete proof
;; needs the Robertson-Sanders-Seymour-Thomas unavoidable set of 633
;; configurations and their reducibility certificates (JCTB 1997), or the
;; full Coq/Lean formalisation of Gonthier's hypermap proof (Coq 2005;
;; the 2026 Lean 4 port has about 115,000 declarations).  Pure TEL has
;; no planar-map, topology or finite-graph library, and its kernel-checked
;; `decide' cannot replace those certificates by a short proof.
;;
;; What is proved here, from scratch in pure TEL, is the strongest short
;; structural core below: every finite graph with a vertex order in which
;; each vertex has at most THREE earlier neighbours is 4-colourable.
;; Such graphs are 3-degenerate; they include all forests, outerplanar
;; graphs and series-parallel graphs, as well as K4.  The same proof gives
;; k+1 colours from at most k earlier neighbours; here k = 3 gives the
;; exact four colours of the theorem for this class.
;;
;; A graph on vertices 0..n-1 is represented by an adjacency list ADJ of
;; length n.  Entry i lists only neighbours j < i of vertex i.
;;
;;   valid-from 0 ADJ  -- every listed neighbour is earlier than its vertex
;;   sparse-from ADJ   -- every entry has at most 3 neighbours
;;
;; `greedy' scans the vertices and picks, at each vertex, the least colour
;; in {0,1,2,3} absent from its earlier neighbours.  The main theorem
;; `four-color-degenerate' proves that the result has length n, all its
;; colours are below 4, and no vertex has the colour of an earlier
;; neighbour.  `k4-example' computes the greedy colours (0 1 2 3) of K4.

(require 'tel)


(defun hit (k used)
  (if (member k used) 1 0))
(tel-declare hit ((k nat) (used (list nat))) :returns nat)

(defun four-hits (used)
  (+ (hit 0 used) (hit 1 used) (hit 2 used) (hit 3 used)))
(tel-declare four-hits ((used (list nat))) :returns nat)

(tel-theorem four-hits-le-length ((used (list nat)))
  :prop (<= (four-hits used) (length used))
  :by
  ((induction used
     (nil (simp hit four-hits))
     ((cons a rest ih)
      (simp four-hits hit :at ih)
      (simp four-hits hit)
      (split)
      (all-goals (grind))))))

(tel-theorem all-four-length ((used (list nat)))
  :prop (implies (and (member 0 used) (member 1 used) (member 2 used) (member 3 used))
                 :then (>= (length used) 4))
  :by ((intro h)
       (obtain (m0 m1 m2 m3) :from h)
       (have h0 (= (hit 0 used) 1) :by ((simp hit) (grind)))
       (have h1 (= (hit 1 used) 1) :by ((simp hit) (grind)))
       (have h2 (= (hit 2 used) 1) :by ((simp hit) (grind)))
       (have h3 (= (hit 3 used) 1) :by ((simp hit) (grind)))
       (have hsum (= (four-hits used) 4) :by ((simp four-hits) (grind)))
       (have le :from (four-hits-le-length used))
       (omega)))

(defun free-color (k used)
  (if (> k 3)
      4
    (if (member k used)
        (free-color (+ k 1) used)
      k)))
(tel-declare free-color ((k nat) (used (list nat))) :returns nat
  :termination-by (max 0 (- 4 k)))

(tel-theorem free-color-zero ((used (list nat)))
  :prop (implies (<= (length used) 3)
                 :then (and (< (free-color 0 used) 4)
                            (not (member (free-color 0 used) used))))
  :by
  ((intro h)
   (simp free-color)
   (by-cases m0 (member 0 used)
     (t
      (simp m0)
      (by-cases m1 (member 1 used)
        (t
         (simp m1)
         (by-cases m2 (member 2 used)
           (t
            (simp m2)
            (by-cases m3 (member 3 used)
              (t
               (simp m3)
               (have len :from (all-four-length used))
               (grind))
              (nil
               (simp m3))))
           (nil
            (simp m2))))
        (nil
         (simp m1))))
     (nil
      (simp m0)))))

(defun color-at (i colors)
  (if (null colors)
      0
    (if (= i 0)
        (car colors)
      (color-at (- i 1) (cdr colors)))))
(tel-declare color-at ((i nat) (colors (list nat))) :returns nat
  :termination-by (length colors))

(defun neighbor-colors (ns colors)
  (if (null ns)
      nil
    (cons (color-at (car ns) colors)
          (neighbor-colors (cdr ns) colors))))
(tel-declare neighbor-colors ((ns (list nat)) (colors (list nat))) :returns (list nat)
  :termination-by (length ns))

(defun avoids (c ns colors)
  (if (null ns)
      t
    (and (not (= c (color-at (car ns) colors)))
         (avoids c (cdr ns) colors))))
(tel-declare avoids ((c nat) (ns (list nat)) (colors (list nat))) :returns bool
  :termination-by (length ns))

(defun below-all (limit ns)
  (if (null ns)
      t
    (and (< (car ns) limit)
         (below-all limit (cdr ns)))))
(tel-declare below-all ((limit nat) (ns (list nat))) :returns bool
  :termination-by (length ns))

(defun valid-from (i adj)
  (if (null adj)
      t
    (and (below-all i (car adj))
         (valid-from (+ i 1) (cdr adj)))))
(tel-declare valid-from ((i nat) (adj (list (list nat)))) :returns bool
  :termination-by (length adj))

(defun sparse-from (adj)
  (if (null adj)
      t
    (and (<= (length (car adj)) 3)
         (sparse-from (cdr adj)))))
(tel-declare sparse-from ((adj (list (list nat)))) :returns bool
  :termination-by (length adj))

(defun greedy (adj colors)
  (if (null adj)
      colors
    (greedy (cdr adj)
            (append colors (list (free-color 0 (neighbor-colors (car adj) colors)))))))
(tel-declare greedy ((adj (list (list nat))) (colors (list nat))) :returns (list nat)
  :termination-by (length adj))

(tel-theorem neighbor-colors-length ((ns (list nat)) (colors (list nat)))
  :prop (<= (length (neighbor-colors ns colors)) (length ns))
  :by ((induction ns
         (nil (simp neighbor-colors))
         ((cons x xs ih)
          (rw (neighbor-colors (cons x xs) colors))
          (grind)))))

(tel-theorem neighbor-colors-three ((ns (list nat)) (colors (list nat)))
  :prop (implies (<= (length ns) 3)
                 :then (<= (length (neighbor-colors ns colors)) 3))
  :by ((intro h)
       (have le :from (neighbor-colors-length ns colors))
       (omega)))

(tel-theorem avoids-neighbor-colors ((c nat) (ns (list nat)) (colors (list nat)))
  :prop (implies (not (member c (neighbor-colors ns colors)))
                 :then (avoids c ns colors))
  :by ((intro h)
       (induction ns
         (nil (simp avoids))
         ((cons x xs ih)
          (rw (avoids c (cons x xs) colors))
          (rw (neighbor-colors (cons x xs) colors) :at h)
          (grind)))))

(tel-theorem free-color-avoids ((ns (list nat)) (colors (list nat)))
  :prop (implies (<= (length ns) 3)
                 :then (avoids (free-color 0 (neighbor-colors ns colors)) ns colors))
  :by ((intro h)
       (have hn :from (neighbor-colors-three ns colors h))
       (have fc :from (free-color-zero (neighbor-colors ns colors) hn))
       (obtain (lt nf) :from fc)
       (exact (avoids-neighbor-colors (free-color 0 (neighbor-colors ns colors)) ns colors nf))))

(tel-theorem color-at-append-left ((i nat) (colors (list nat)) (c nat))
  :prop (implies (< i (length colors))
                 :then (= (color-at i (append colors (list c)))
                          (color-at i colors)))
  :by ((intro h)
       (induction colors :generalizing (i)
         (nil (grind))
         ((cons x xs ih)
          (cases i
            (zero (simp color-at))
            ((succ k)
             (simp :at h)
             (rw (color-at (+ k 1) (append (cons x xs) (list c))))
             (rw (color-at (+ k 1) (cons x xs)))
             (simp)
             (have small (< k (length xs)) :by (omega))
             (exact (ih k small))))))))

(tel-theorem color-at-append-length ((colors (list nat)) (c nat))
  :prop (= (color-at (length colors) (append colors (list c))) c)
  :by ((induction colors
         (nil (simp color-at))
         ((cons x xs ih)
          (simp)
          (rw (color-at (+ (length xs) 1) (cons x (append xs (list c)))))
          (simp)
          (exact ih)))))

(defun proper-from (i adj colors)
  (if (null adj)
      t
    (and (avoids (color-at i colors) (car adj) colors)
         (proper-from (+ i 1) (cdr adj) colors))))
(tel-declare proper-from ((i nat) (adj (list (list nat))) (colors (list nat))) :returns bool
  :termination-by (length adj))

(tel-theorem below-all-member ((limit nat) (ns (list nat)) (x nat))
  :prop (implies (below-all limit ns) (member x ns) :then (< x limit))
  :by ((intro h hm)
       (induction ns
         (nil (grind))
         ((cons y ys ih)
          (rw (below-all limit (cons y ys)) :at h)
          (grind)))))

(tel-theorem color-at-greedy-before ((i nat) (adj (list (list nat))) (colors (list nat)))
  :prop (implies (< i (length colors))
                 :then (= (color-at i (greedy adj colors)) (color-at i colors)))
  :by ((intro h)
       (induction adj :generalizing (i colors)
         (nil (simp greedy))
         ((cons ns rest ih)
          (rw (greedy (cons ns rest) colors))
          (have lenc (<= (length colors) (length (append colors (list (free-color 0 (neighbor-colors ns colors))))))
                :by (grind))
          (have hlt (< i (length (append colors (list (free-color 0 (neighbor-colors ns colors))))))
                :by (omega))
          (have ih2 :from (ih i (append colors (list (free-color 0 (neighbor-colors ns colors)))) hlt))
          (have left :from (color-at-append-left i colors (free-color 0 (neighbor-colors ns colors)) h))
          (rw (<- left))
          (exact ih2)))))

(tel-theorem avoids-cons ((c nat) (y nat) (ys (list nat)) (colors (list nat)))
  :prop (iff (avoids c (cons y ys) colors)
             (and (not (= c (color-at y colors)))
                  (avoids c ys colors)))
  :by ((simp (avoids c (cons y ys) colors))))

(tel-theorem avoids-cong ((c nat) (d nat) (ns (list nat)) (c1 (list nat)) (c2 (list nat)))
  :prop (implies (= c d)
                 (avoids c ns c1)
                 (forall ((j nat)) (implies (member j ns)
                                            (= (color-at j c1) (color-at j c2))))
                 :then (avoids d ns c2))
  :by ((intro heq ha hall)
       (induction ns
         (nil (simp avoids))
         ((cons y ys ih)
          (rw (avoids-cons c y ys c1) :at ha)
          (rw (avoids-cons d y ys c2))
          (have hm (member y (cons y ys)) :by (grind))
          (have hyeq (= (color-at y c1) (color-at y c2)) :by (grind))
          (have hrest (forall ((j nat)) (implies (member j ys) (= (color-at j c1) (color-at j c2))))
                :by ((intro j) (intro hj)
                     (have hmem (member j (cons y ys)) :by (grind))
                     (exact (hall j hmem))))
          (obtain (haneq harest) :from ha)
          (have ihres :from (ih harest hrest))
          (grind)))))

(tel-theorem valid-from-cons ((i nat) (ns (list nat)) (rest (list (list nat))))
  :prop (iff (valid-from i (cons ns rest))
             (and (below-all i ns) (valid-from (+ i 1) rest)))
  :by ((rw (valid-from i (cons ns rest))) (simp)))

(tel-theorem sparse-from-cons ((ns (list nat)) (rest (list (list nat))))
  :prop (iff (sparse-from (cons ns rest))
             (and (<= (length ns) 3) (sparse-from rest)))
  :by ((rw (sparse-from (cons ns rest))) (simp)))

(tel-theorem proper-from-cons ((i nat) (ns (list nat)) (rest (list (list nat))) (colors (list nat)))
  :prop (iff (proper-from i (cons ns rest) colors)
             (and (avoids (color-at i colors) ns colors)
                  (proper-from (+ i 1) rest colors)))
  :by ((rw (proper-from i (cons ns rest) colors)) (simp)))

(tel-theorem greedy-proper ((i nat) (adj (list (list nat))) (colors (list nat)))
  :prop (implies (valid-from i adj)
                 (sparse-from adj)
                 (= (length colors) i)
                 :then (proper-from i adj (greedy adj colors)))
  :by
  ((intro hv hs hl)
   (induction adj :generalizing (i colors)
     (nil (simp proper-from greedy))
     ((cons ns rest ih)
      (rw (greedy (cons ns rest) colors))
      (simp)
      (abbrev c (free-color 0 (neighbor-colors ns colors)))
      (abbrev appended (append colors (list c)))
      (abbrev final (greedy rest appended))
      (rw (proper-from-cons i ns rest final))
      (rw (valid-from-cons i ns rest) :at hv)
      (rw (sparse-from-cons ns rest) :at hs)
      (obtain (hbelow hvrest) :from hv)
      (obtain (hshort hsrest) :from hs)
      (have lenapp (= (length appended) (+ i 1)) :by (grind))
      (have ihres :from (ih (+ i 1) appended hvrest hsrest lenapp))
      (have hltapp (< i (length appended)) :by (omega))
      (have hcbefore (= (color-at i final) (color-at i appended))
            :by (exact (color-at-greedy-before i rest appended hltapp)))
      (have hci (= (color-at i appended) c)
            :by ((rw (<- hl)) (exact (color-at-append-length colors c))))
      (have hcval (= (color-at i final) c)
            :by ((rw hcbefore) (exact hci)))
      (have hall (forall ((j nat)) (implies (member j ns)
                                            (= (color-at j colors) (color-at j final))))
            :by ((intro (j nat))
                 (intro hj)
                 (have hbound :from (below-all-member i ns j hbelow hj))
                 (have hjapp (< j (length appended)) :by (omega))
                 (have e1 (= (color-at j final) (color-at j appended))
                       :by (exact (color-at-greedy-before j rest appended hjapp)))
                 (have hjc (< j (length colors)) :by (omega))
                 (have e2 (= (color-at j appended) (color-at j colors))
                       :by (exact (color-at-append-left j colors c hjc)))
                 (have e3 (= (color-at j final) (color-at j colors)) :by (grind))
                 (grind)))
      (have hcs (= c (color-at i final)) :by (grind))
      (have hfac :from (free-color-avoids ns colors hshort))
      (have hpart1 :from (avoids-cong c (color-at i final) ns colors final hcs hfac hall))
      (grind)))))

(defun below-four (colors)
  (if (null colors)
      t
    (and (< (car colors) 4)
         (below-four (cdr colors)))))
(tel-declare below-four ((colors (list nat))) :returns bool
  :termination-by (length colors))

(tel-theorem below-four-append ((xs (list nat)) (c nat))
  :prop (iff (below-four (append xs (list c)))
             (and (below-four xs) (< c 4)))
  :by ((induction xs
         (nil (simp below-four))
         ((cons x xs ih)
          (simp)
          (rw (below-four (cons x (append xs (list c)))))
          (rw (below-four (cons x xs)))
          (grind)))))

(tel-theorem free-color-lt-four ((used (list nat)))
  :prop (implies (<= (length used) 3)
                 :then (< (free-color 0 used) 4))
  :by ((intro h)
       (have fc :from (free-color-zero used h))
       (obtain (lt nf) :from fc)
       (exact lt)))

(tel-theorem greedy-below4 ((adj (list (list nat))) (colors (list nat)))
  :prop (implies (sparse-from adj)
                 (below-four colors)
                 :then (below-four (greedy adj colors)))
  :by ((intro hs hb)
       (induction adj :generalizing (colors)
         (nil (simp greedy) (exact hb))
         ((cons ns rest ih)
          (rw (greedy (cons ns rest) colors))
          (simp)
          (rw (sparse-from-cons ns rest) :at hs)
          (obtain (hshort hsrest) :from hs)
          (abbrev c (free-color 0 (neighbor-colors ns colors)))
          (have hn :from (neighbor-colors-three ns colors hshort))
          (have fc :from (free-color-zero (neighbor-colors ns colors) hn))
          (obtain (hclt hnf) :from fc)
          (have hba :from (below-four-append colors c))
          (have hbapp (below-four (append colors (list c))) :by ((rw hba) (grind)))
          (have ihres :from (ih (append colors (list c)) hsrest hbapp))
          (exact ihres)))))

(tel-theorem greedy-length ((adj (list (list nat))) (colors (list nat)))
  :prop (= (length (greedy adj colors)) (+ (length colors) (length adj)))
  :by ((induction adj :generalizing (colors)
         (nil (simp greedy))
         ((cons ns rest ih)
          (rw (greedy (cons ns rest) colors))
          (simp)
          (abbrev c (free-color 0 (neighbor-colors ns colors)))
          (have ihres :from (ih (append colors (list c))))
          (grind)))))

(tel-theorem greedy-length-nil ((adj (list (list nat))))
  :prop (= (length (greedy adj nil)) (length adj))
  :by ((have h :from (greedy-length adj nil))
       (grind)))

(defun four-coloring-p (adj colors)
  (and (= (length colors) (length adj))
       (below-four colors)
       (proper-from 0 adj colors)))
(tel-declare four-coloring-p ((adj (list (list nat))) (colors (list nat))) :returns bool)

(tel-theorem four-coloring-p-unfold ((adj (list (list nat))) (colors (list nat)))
  :prop (iff (four-coloring-p adj colors)
             (and (= (length colors) (length adj))
                  (below-four colors)
                  (proper-from 0 adj colors)))
  :by (simp four-coloring-p))

(tel-theorem four-color-degenerate ((adj (list (list nat))))
  :prop (implies (valid-from 0 adj)
                 (sparse-from adj)
                 :then (four-coloring-p adj (greedy adj nil)))
  :by ((intro hv hs)
       (have len0 (= (length (the (list nat) nil)) 0) :by (simp))
       (have gp :from (greedy-proper 0 adj nil hv hs len0))
       (have bf0 (below-four nil) :by (simp below-four))
       (have gb :from (greedy-below4 adj nil hs bf0))
       (have gl :from (greedy-length-nil adj))
       (simp four-coloring-p)
       (grind)))

(tel-theorem k4-example ()
  :prop (equal (greedy (list (list) (list 0) (list 0 1) (list 0 1 2)) nil)
               (list 0 1 2 3))
  :by (decide))
;;; four-color-degenerate.el ends here
