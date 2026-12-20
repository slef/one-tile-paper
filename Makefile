.PHONY: all website clean
PANDOC ?= pandoc

all: paper.pdf slop.pdf

website: paper.pdf slop.pdf website/index.md website/style.css
	mkdir -p build/site
	$(PANDOC) --standalone --to=html5 --css=style.css website/index.md -o build/site/index.html
	cp website/style.css paper.pdf slop.pdf build/site/

paper.pdf slop.pdf: %.pdf: %.texlish paper.bib alpha-key.bst
	texlish --pdf -interaction=nonstopmode -halt-on-error $<

# Leanquote package, official logo, and licenses from https://github.com/slef/leanquote/tree/806b4936251014d1ce89bb16eada65d2b442b9f0
paper.pdf slop.pdf: leanquote.sty leanquote-logo.pdf $(wildcard OneTile/*.lean)

clean:
	rm -f paper.tex slop.tex *.aux *.bbl *.blg *.fdb_latexmk *.fls *.log *.out *.synctex.gz
